/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Support
import TauCeti.Algebra.Category.ModuleCat.Simple

/-!
# Comparing standard kernels

The standard kernel shrinks as more labels are allowed. Testing the old standard
against the new support condition gives an exact criterion for this inclusion.
In particular, isomorphic standards have the same kernel in their common projective.

The simple quotients of a standard kernel have excluded labels. Conversely, any
submodule all of whose simple quotients have excluded labels lies in the kernel
if its submodule lattice is coatomic.

## References

* A. Rodriguez Rasmussen, [Quasi-hereditary skew group algebras](https://arxiv.org/abs/2305.06825),
  Lemma 2.6(1), for simple quotients of trace kernels.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)

variable [r : LE I]

/-- Enlarging the set of allowed labels at a fixed label shrinks its standard kernel. -/
theorem standardKernel_le_of_le (P : I → ModuleCat.{v} R) (s : I → I → Prop)
    (i : I) (h : ∀ j, j ≤ i → s j i) :
    @standardKernel R _ I ⟨s⟩ P i ≤ standardKernel P i := by
  rw [@standardKernel_def R _ I ⟨s⟩]
  exact traceFamily_le_standardKernel P i (fun j : {j // ¬s j i} ↦ j.val)
    (fun j e ↦ j.property (h _ e))

/-- The simple quotients of the standard kernel are among the excluded labels. -/
theorem not_le_of_standardKernel_hom_ne_zero (i j : I)
    {f : ModuleCat.of R (standardKernel D.P i) ⟶ D.L j} (hf : f ≠ 0) : ¬ j ≤ i := by
  intro hji
  let K := standardKernel D.P i
  have h : K ≤ (LinearMap.ker f.hom).map K.subtype := by
    refine (standardKernel_le_iff D.P i _).mpr fun k hk g ↦ ?_
    let u := g.hom.codRestrict K fun x ↦ range_le_standardKernel D.P i k hk g ⟨x, rfl⟩
    have hu : ModuleCat.ofHom u ≫ f = 0 := by
      by_contra hne
      exact hk ((D.distinct k j ((D.nonempty_iso_simple_iff_exists_ne_zero k _).2
        ⟨_, hne⟩)).symm ▸ hji)
    rintro _ ⟨x, rfl⟩
    have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hu) x
    exact ⟨u x, LinearMap.mem_ker.mpr hx, rfl⟩
  apply hf
  ext x
  obtain ⟨y, hy, he⟩ := h x.property
  exact (Subtype.ext he : y = x) ▸ LinearMap.mem_ker.mp hy

/-- If every simple quotient of a submodule is excluded at `i`, the standard projection
kills it, provided every proper submodule lies in a maximal one. -/
theorem le_standardKernel_of_forall_hom_ne_zero (i : I) (K : Submodule R (D.P i))
    [IsCoatomic (Submodule R K)] (h : ∀ j, ∀ f : ModuleCat.of R K ⟶ D.L j, f ≠ 0 → ¬ j ≤ i) :
    K ≤ standardKernel D.P i := by
  let g := (standardQuotientπ D.P i).hom.comp K.subtype
  let M := ModuleCat.of R (LinearMap.range g)
  have hsurj := g.surjective_rangeRestrict
  have : IsCoatomic (Submodule R M) :=
    (Submodule.orderIsoMapComap g.quotKerEquivRange).isCoatomic_iff.mp
      ((Submodule.comapMkQRelIso (LinearMap.ker g)).isCoatomic_iff.mpr inferInstance)
  have hm : IsZero M := by
    by_contra hn
    obtain ⟨S, hS, p, hp⟩ := ModuleCat.exists_epi_simple M hn
    obtain ⟨j, ⟨e⟩⟩ := D.complete S
    let q : ModuleCat.of R K ⟶ M := ModuleCat.ofHom g.rangeRestrict
    have : Epi q := (ModuleCat.epi_iff_surjective q).2 hsurj
    have hj := h j (q ≫ p ≫ e.hom) (fun hz ↦ Simple.not_isZero (D.L j)
      (IsZero.of_epi_eq_zero _ hz))
    have hM := supportedOn_standardQuotient D i
    have : Mono (ModuleCat.ofHom (LinearMap.range g).subtype) :=
      (ModuleCat.mono_iff_injective _).2 (Submodule.injective_subtype _)
    have hsub := (D.supportedOn {k | k ≤ i}).prop_of_mono
      (ModuleCat.ofHom (LinearMap.range g).subtype) hM
    exact hj ((D.supportedOn_simple_iff _ j).mp
      ((D.supportedOn {k | k ≤ i}).prop_of_epi (p ≫ e.hom) hsub))
  rw [← ker_standardQuotientπ]
  intro x hx
  exact congrArg Subtype.val (ModuleCat.isZero_iff_subsingleton.mp hm |>.elim
    (g.rangeRestrict ⟨x, hx⟩) 0)

/-- Testing an old standard against a new support condition compares the two kernels. -/
theorem standardKernel_le_standardKernel_iff (s : I → I → Prop) (i : I) :
    @standardKernel R _ I ⟨s⟩ D.P i ≤ standardKernel D.P i ↔
      D.supportedOn {k | s k i} (standardQuotient D.P i) := by
  rw [← ker_standardQuotientπ D.P i]
  exact @standardKernel_le_ker_iff_supportedOn R _ I D ⟨s⟩ i _ (standardQuotientπ D.P i) _

/-- Labelled standards are isomorphic exactly when their defining kernels coincide
inside the same projective. The isomorphism need not respect the projections. -/
theorem nonempty_iso_standardQuotient_iff_standardKernel_eq (s : I → I → Prop) (i : I) :
    Nonempty (standardQuotient D.P i ≅ @standardQuotient R _ I ⟨s⟩ D.P i) ↔
      standardKernel D.P i = @standardKernel R _ I ⟨s⟩ D.P i := by
  constructor
  · rintro ⟨e⟩
    apply le_antisymm
    · exact (@standardKernel_le_standardKernel_iff R _ I D ⟨s⟩ r.le i).mpr
        ((D.supportedOn _).prop_of_iso e (supportedOn_standardQuotient D i))
    · exact (standardKernel_le_standardKernel_iff D s i).mpr
        ((D.supportedOn _).prop_of_iso e.symm (@supportedOn_standardQuotient R _ I D ⟨s⟩ i))
  · intro h
    exact ⟨standardQuotientIsoOfKerEq D.P i (@standardQuotientπ R _ I ⟨s⟩ D.P i)
      ((@ker_standardQuotientπ R _ I ⟨s⟩ D.P i).trans h.symm)⟩

end TauCeti.StratifiedAlgebras
