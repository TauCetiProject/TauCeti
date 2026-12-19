/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Head

/-!
# Proper standard modules

Quotient the standard module by the traces in its radical of projectives whose labels
are not strictly lower. Only the labels in the same stratum can contribute. Working in
the radical preserves the simple head, even when the preorder has ties.

The universal property tests the image of the radical. In particular every map to a
module with strictly lower radical factors uniquely through the proper standard.

## References

* I. Ágoston, V. Dlab and E. Lukács,
  [Stratified algebras](https://agostoni.web.elte.hu/papers/stratified.pdf),
  Definitions 1.1–1.2 for the totally ordered case. Here the support condition applies
  to the whole stratum, over an arbitrary ring with labelled projective covers.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I]
  (D : LabelledCovers.{u, v} R I) (i : I)

/-- The submodule removed from a standard to obtain its proper standard. -/
noncomputable def properStandardKernel : Submodule R (standardQuotient D.P i) :=
  let J := Module.jacobson R (standardQuotient D.P i)
  (Module.traceFamily R (fun j : {j // ¬j < i} ↦ ↥(D.P j)) J).map J.subtype

/-- Only covers in the stratum of the label contribute to the comparison kernel. -/
theorem properStandardKernel_eq_map_traceFamily :
    properStandardKernel D i =
      (Module.traceFamily R (fun j : {j // j ≤ i ∧ i ≤ j} ↦ ↥(D.P j))
        (Module.jacobson R (standardQuotient D.P i))).map
          (Module.jacobson R (standardQuotient D.P i)).subtype := by
  let J := Module.jacobson R (standardQuotient D.P i)
  unfold properStandardKernel
  apply congrArg (Submodule.map J.subtype)
  refine le_antisymm ?_ (Module.traceFamily_comp_le R
    (fun j : {j // ¬j < i} ↦ ↥(D.P j)) J
    (fun j : {j // j ≤ i ∧ i ≤ j} ↦ ⟨j, not_lt_of_ge j.property.2⟩))
  rw [Module.traceFamily_le_iff]
  intro j f
  by_cases h : j.val ≤ i
  · have hij : i ≤ j.val := not_lt_iff_le_imp_ge.mp j.property h
    exact Module.range_le_traceFamily R (fun l : {l // l ≤ i ∧ i ≤ l} ↦ ↥(D.P l)) J
      ⟨j, h, hij⟩ f
  · have hz := hom_jacobson_standardQuotient_eq_zero D.P i j h (ModuleCat.ofHom f)
    have hf : f = 0 := by
      simpa only [ModuleCat.hom_ofHom, ModuleCat.hom_zero] using congrArg ModuleCat.Hom.hom hz
    rw [hf, LinearMap.range_zero]
    exact bot_le

/-- The proper standard at a label of a preorder. -/
noncomputable abbrev properStandard : ModuleCat.{v} R :=
  ModuleCat.of R (standardQuotient D.P i ⧸ properStandardKernel D i)

/-- The comparison from a standard to its proper standard. -/
noncomputable def properStandardπ : standardQuotient D.P i ⟶ properStandard D i :=
  ModuleCat.ofHom (properStandardKernel D i).mkQ

/-- The comparison is the native projection modulo the radical traces. -/
@[simp↓]
theorem properStandardπ_hom :
    (properStandardπ D i).hom = (properStandardKernel D i).mkQ := by
  rfl

instance : Epi (properStandardπ D i) :=
  (ModuleCat.epi_iff_surjective _).2 (properStandardKernel D i).mkQ_surjective

/-- The comparison kills exactly the specified traces. -/
@[simp↓]
theorem ker_properStandardπ :
    LinearMap.ker (properStandardπ D i).hom = properStandardKernel D i :=
  Submodule.ker_mkQ _

/-- The comparison does not remove any part of the head. -/
theorem properStandardKernel_le_jacobson :
    properStandardKernel D i ≤ Module.jacobson R (standardQuotient D.P i) := by
  exact Submodule.map_subtype_le _ _

variable {N : ModuleCat.{v} R}

/-- A map kills the comparison kernel precisely when the image of the radical is
supported on strictly lower strata. -/
theorem properStandardKernel_le_ker_iff (g : standardQuotient D.P i ⟶ N) :
    properStandardKernel D i ≤ LinearMap.ker g.hom ↔
      D.supportedOn {j | j < i}
        (ModuleCat.of R ((Module.jacobson R (standardQuotient D.P i)).map g.hom)) := by
  let J := Module.jacobson R (standardQuotient D.P i)
  have hrange : LinearMap.range (g.hom.comp J.subtype) = J.map g.hom := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [properStandardKernel, Submodule.map_le_iff_le_comap, ← LinearMap.ker_comp, ← hrange]
  exact Module.traceFamily_le_ker_iff_rightOrthogonal_range
    (fun j : {j // ¬j < i} ↦ D.P j)
    (ModuleCat.ofHom (g.hom.comp J.subtype) : ModuleCat.of R J ⟶ N)

/-- The universal property for arbitrary maps, including those with unsupported target. -/
theorem existsUnique_properStandardπ_comp_eq_iff (g : standardQuotient D.P i ⟶ N) :
    (∃! f : properStandard D i ⟶ N, properStandardπ D i ≫ f = g) ↔
      D.supportedOn {j | j < i}
        (ModuleCat.of R ((Module.jacobson R (standardQuotient D.P i)).map g.hom)) := by
  rw [← properStandardKernel_le_ker_iff]
  constructor
  · rintro ⟨f, rfl, _⟩
    rw [← ker_properStandardπ]
    exact LinearMap.ker_le_ker_comp (properStandardπ D i).hom f.hom
  · intro h
    let f := ModuleCat.ofHom ((properStandardKernel D i).liftQ g.hom h)
    have hf : properStandardπ D i ≫ f = g := ModuleCat.hom_ext (Submodule.liftQ_mkQ _ _ _)
    exact ⟨f, hf, fun _ e ↦ (cancel_epi (properStandardπ D i)).1 (e.trans hf.symm)⟩

/-- The comparison kernel vanishes under any map into a module whose radical is
supported on labels strictly below the source label. -/
theorem properStandardKernel_le_ker_of_supportedOn_jacobson
    (h : D.supportedOn {j | j < i} (ModuleCat.of R (Module.jacobson R N)))
    (g : standardQuotient D.P i ⟶ N) :
    properStandardKernel D i ≤ LinearMap.ker g.hom := by
  apply (properStandardKernel_le_ker_iff D i g).2
  let k := Submodule.inclusion (Module.map_jacobson_le g.hom)
  have : Mono (ModuleCat.ofHom k) :=
    (ModuleCat.mono_iff_injective _).2
      (Submodule.inclusion_injective (Module.map_jacobson_le g.hom))
  exact (D.supportedOn {j | j < i}).prop_of_mono (ModuleCat.ofHom k) h

/-- Descent along the comparison to a target with strictly lower radical. -/
noncomputable def properStandardLift (N : ModuleCat.{v} R)
    (h : D.supportedOn {j | j < i} (ModuleCat.of R (Module.jacobson R N)))
    (g : standardQuotient D.P i ⟶ N) : properStandard D i ⟶ N :=
  ModuleCat.ofHom ((properStandardKernel D i).liftQ g.hom
    (properStandardKernel_le_ker_of_supportedOn_jacobson D i h g))

/-- Precomposing a descended morphism recovers the original morphism. -/
@[reassoc (attr := simp)]
theorem properStandardπ_lift (N : ModuleCat.{v} R)
    (h : D.supportedOn {j | j < i} (ModuleCat.of R (Module.jacobson R N)))
    (g : standardQuotient D.P i ⟶ N) :
    properStandardπ D i ≫ properStandardLift D i N h g = g :=
  ModuleCat.hom_ext (Submodule.liftQ_mkQ _ _ _)

/-- Every map into a module with strictly lower radical descends uniquely. -/
theorem existsUnique_properStandardπ_comp_eq
    (h : D.supportedOn {j | j < i} (ModuleCat.of R (Module.jacobson R N)))
    (g : standardQuotient D.P i ⟶ N) :
    ∃! f : properStandard D i ⟶ N, properStandardπ D i ≫ f = g :=
  (existsUnique_properStandardπ_comp_eq_iff D i g).2
    ((properStandardKernel_le_ker_iff D i g).1
      (properStandardKernel_le_ker_of_supportedOn_jacobson D i h g))

/-- The proper standard is supported on the lower set of its label. -/
@[simp↓]
theorem supportedOn_properStandard :
    D.supportedOn {j | j ≤ i} (properStandard D i) :=
  (D.supportedOn {j | j ≤ i}).prop_of_epi (properStandardπ D i)
    (supportedOn_standardQuotient D i)

/-- The radical of the proper standard has no factors from its own stratum. -/
@[simp↓]
theorem supportedOn_jacobson_properStandard :
    D.supportedOn {j | j < i} (ModuleCat.of R (Module.jacobson R (properStandard D i))) := by
  have h := (properStandardKernel_le_ker_iff D i (properStandardπ D i)).1
    (ker_properStandardπ D i).ge
  rwa [map_jacobson_of_standardQuotient D i (properStandardπ D i)] at h

end TauCeti.StratifiedAlgebras
