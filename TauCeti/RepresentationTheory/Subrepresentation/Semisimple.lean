/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.GroupTheory.Perm.Basic
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.Triangular
import TauCeti.LinearAlgebra.LinearMap.PseudoInverse
import TauCeti.RepresentationTheory.AsModule
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Subrepresentations of a semisimple representation

A representation is semisimple when every subrepresentation has a complementary subrepresentation
(`Representation.IsSemisimpleRepresentation`). This file records consequences and criteria.

A representation that maps injectively and equivariantly into a semisimple one is semisimple
(`Representation.IntertwiningMap.isSemisimpleRepresentation_of_injective`), and so is the image of
a semisimple representation under a surjective intertwining map
(`Representation.IntertwiningMap.isSemisimpleRepresentation_of_surjective`), in particular the range
of an intertwining map out of a semisimple representation
(`Representation.IntertwiningMap.isSemisimpleRepresentation_range`). These are Mathlib's
`IsSemisimpleModule.of_injective` and `IsSemisimpleModule.of_surjective` for the modules over the
group algebra.

A trivial representation is semisimple, in every characteristic
(`Representation.isSemisimpleRepresentation_trivial`): every subspace is invariant.

The dual of a finite-dimensional semisimple representation is semisimple
(`Representation.isSemisimpleRepresentation_dual`): annihilators exchange the subrepresentations
of `σ` and of `σ.dual` and carry complements to complements.

A representation is semisimple exactly when it is the sum of its irreducible subrepresentations
(`Representation.isSemisimpleRepresentation_iff_iSup_atoms_eq_top`).

Every subrepresentation `S` of a semisimple representation has an equivariant projection onto it
(`Subrepresentation.exists_equivariant_projection`): the first component of the splitting
`Subrepresentation.equivProdOfIsCompl` along a complement of `S`. Conversely, the kernel of an
equivariant projection onto `S` is an invariant complement of `S`, so a representation is
semisimple exactly when every subrepresentation has an equivariant projection onto it
(`Representation.isSemisimpleRepresentation_iff_forall_exists_equivariant_projection`). An
equivariant projection on a space `X` containing `W` as an equivariant retract restricts to one on
`W` (`Subrepresentation.exists_equivariant_projection_of_retract`); this is how semisimplicity
descends along extension of scalars and along induction.

A representation spanned by subrepresentations that carry semisimple representations is semisimple
(`Representation.isSemisimpleRepresentation_of_iSup_eq_top`). This is Mathlib's statement for the
modules over the group algebra, carried across the supremum by
`Subrepresentation.mem_iSup_asSubmodule_iff`. Restriction along a homomorphism `f` with
`ρ ∘ f` and `ρ` having the same image, for instance a surjective one, does not change semisimplicity
(`MonoidHom.isSemisimpleRepresentation_comp_iff_of_range_subset`).

## Main results

* `Representation.IntertwiningMap.isSemisimpleRepresentation_of_injective`: a representation with
  an injective intertwining map into a semisimple representation is semisimple.
* `Representation.IntertwiningMap.isSemisimpleRepresentation_of_surjective`: a representation with
  a surjective intertwining map from a semisimple representation is semisimple.
* `Representation.IntertwiningMap.exists_comp_eq_id_of_surjective`: a surjective intertwining map
  out of a semisimple representation has a section.
* `Representation.IntertwiningMap.exists_comp_eq_of_injective`: an intertwining map extends along an
  injective intertwining map into a semisimple representation.
* `Representation.IntertwiningMap.exists_comp_comp_eq_self`: an intertwining map `f` between
  semisimple representations has a pseudo-inverse, an intertwining map `g` with `f ∘ g ∘ f = f`.
* `Representation.IntertwiningMap.isSemisimpleRepresentation_range`: the range of an intertwining
  map out of a semisimple representation is semisimple.
* `Representation.Equiv.isSemisimpleRepresentation_iff`: an equivalence of representations
  preserves and reflects semisimplicity.
* `Representation.isSemisimpleModule_asModule`: the module over the monoid algebra attached to a
  semisimple representation is semisimple.
* `Representation.isSemisimpleRepresentation_trivial`: a trivial representation is semisimple, in
  every characteristic.
* `Representation.isSemisimpleRepresentation_of_forall_exists_eq_zpow`: a representation in
  which every element acts as a power of one semisimple operator is semisimple.
* `Representation.isSemisimpleRepresentation_dual`: the dual of a finite-dimensional semisimple
  representation is semisimple.
* `Representation.isSemisimpleRepresentation_iff_iSup_atoms_eq_top`: a representation is
  semisimple exactly when it is the sum of its irreducible subrepresentations.
* `Subrepresentation.exists_isCoatom_notMem`: a nonzero vector of a semisimple representation lies
  outside some maximal subrepresentation.
* `Representation.ker_eq_iInf_ker_of_isSemisimpleRepresentation`: the kernel of a semisimple
  representation is the intersection of the kernels of its irreducible subrepresentations.
* `Subrepresentation.exists_equivariant_projection`: a subrepresentation of a semisimple
  representation has an equivariant projection onto it, and
  `Representation.isSemisimpleRepresentation_iff_forall_exists_equivariant_projection`: a
  representation in which every subrepresentation has one is semisimple.
* `Module.Basis.exists_graded_basis_of_isSemisimpleRepresentation`: a semisimple representation that
  preserves the weight filtration of a basis is graded for a second basis with the same filtration.
* `MonoidHom.isSemisimpleRepresentation_comp_iff_of_range_subset` and
  `MonoidHom.isSemisimpleRepresentation_comp_surjective_iff`: restriction along a homomorphism that
  does not shrink the image of the representation, for instance a surjective one, preserves and
  reflects semisimplicity.
* `Representation.isSemisimpleRepresentation_of_iSup_eq_top`: a representation spanned by
  semisimple subrepresentations is semisimple.
-/

public section

open scoped MonoidAlgebra

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] {ρ : Representation k G W}

/-- The module over the monoid algebra attached to a semisimple representation is semisimple. -/
instance Representation.isSemisimpleModule_asModule [ρ.IsSemisimpleRepresentation] :
    IsSemisimpleModule k[G] ρ.asModule :=
  (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).1 ‹_›

/-- **A representation embedding into a semisimple one is semisimple.** If `f : σ → ρ` is an
injective intertwining map and `ρ` is semisimple, then `σ` is semisimple. -/
theorem Representation.IntertwiningMap.isSemisimpleRepresentation_of_injective
    {σ : Representation k G V} [ρ.IsSemisimpleRepresentation] (f : σ.IntertwiningMap ρ)
    (hf : Function.Injective f) : σ.IsSemisimpleRepresentation := by
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp ‹_›
  exact (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mpr
    (IsSemisimpleModule.of_injective (equivLinearMapAsModule σ ρ f) hf)

/-- **A quotient of a semisimple representation is semisimple.** If `f : ρ → σ` is a surjective
intertwining map and `ρ` is semisimple, then `σ` is semisimple. -/
theorem Representation.IntertwiningMap.isSemisimpleRepresentation_of_surjective
    {σ : Representation k G V} [ρ.IsSemisimpleRepresentation] (f : ρ.IntertwiningMap σ)
    (hf : Function.Surjective f) : σ.IsSemisimpleRepresentation := by
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp ‹_›
  exact (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mpr
    (IsSemisimpleModule.of_surjective (equivLinearMapAsModule ρ σ f) hf)

/-- **A surjective intertwining map out of a semisimple representation splits.** -/
theorem Representation.IntertwiningMap.exists_comp_eq_id_of_surjective
    {σ : Representation k G V} [ρ.IsSemisimpleRepresentation] (f : ρ.IntertwiningMap σ)
    (hf : Function.Surjective f) : ∃ s : σ.IntertwiningMap ρ, f.comp s = IntertwiningMap.id σ := by
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp ‹_›
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property (equivLinearMapAsModule ρ σ f)
    ((equivLinearMapAsModule_surjective_iff f).2 hf) LinearMap.id
  refine ⟨(equivLinearMapAsModule σ ρ).symm s, IntertwiningMap.ext (LinearMap.ext fun w ↦ ?_)⟩
  have h := LinearMap.congr_fun hs (σ.asModuleEquiv.symm w)
  rw [LinearMap.comp_apply, LinearMap.id_apply, equivLinearMapAsModule_apply,
    asModuleEquiv_symm_apply] at h
  simp only [toLinearMap_apply, comp_apply, id_apply, equivLinearMapAsModule_symm_apply,
    asModuleEquiv_apply, asModuleEquiv_symm_apply]
  exact h

/-- **Intertwining maps extend to a semisimple representation.** If `f : σ → ρ` is an injective
intertwining map into a semisimple representation, then every intertwining map out of `σ` factors
through `f`. -/
theorem Representation.IntertwiningMap.exists_comp_eq_of_injective {U : Type*} [AddCommGroup U]
    [Module k U] {σ : Representation k G V} {τ : Representation k G U}
    [ρ.IsSemisimpleRepresentation] (f : σ.IntertwiningMap ρ) (hf : Function.Injective f)
    (g : σ.IntertwiningMap τ) : ∃ h : ρ.IntertwiningMap τ, h.comp f = g := by
  have hf' : Function.Injective (equivLinearMapAsModule σ ρ f) := fun x y hxy ↦ by
    rw [equivLinearMapAsModule_apply, equivLinearMapAsModule_apply] at hxy
    -- `σ.asModule` and `ρ.asModule` are type synonyms of the spaces on which `hf` is stated.
    exact hf hxy
  obtain ⟨h, hh⟩ :=
    IsSemisimpleModule.extension_property _ hf' (equivLinearMapAsModule σ τ g)
  obtain ⟨h, rfl⟩ := (equivLinearMapAsModule ρ τ).surjective h
  exact ⟨h, (equivLinearMapAsModule σ τ).injective
    ((equivLinearMapAsModule_comp h f).trans hh)⟩

/-- **Intertwining maps between semisimple representations have pseudo-inverses**: for such a map
`f` there is an intertwining map `g` in the opposite direction with `f ∘ g ∘ f = f`. -/
theorem Representation.IntertwiningMap.exists_comp_comp_eq_self {U : Type*} [AddCommGroup U]
    [Module k U] {σ : Representation k G U} [ρ.IsSemisimpleRepresentation]
    [σ.IsSemisimpleRepresentation] (f : ρ.IntertwiningMap σ) :
    ∃ g : σ.IntertwiningMap ρ, f.comp (g.comp f) = f := by
  obtain ⟨g, hg⟩ := (equivLinearMapAsModule ρ σ f).exists_comp_comp_eq_self
  obtain ⟨g, rfl⟩ := (equivLinearMapAsModule σ ρ).surjective g
  refine ⟨g, (equivLinearMapAsModule ρ σ).injective ?_⟩
  rw [equivLinearMapAsModule_comp, equivLinearMapAsModule_comp, hg]

/-- **The image of a semisimple representation is semisimple.** The range of an intertwining map
out of a semisimple representation carries a semisimple representation. -/
theorem Representation.IntertwiningMap.isSemisimpleRepresentation_range
    {σ : Representation k G V} [ρ.IsSemisimpleRepresentation] (f : ρ.IntertwiningMap σ) :
    f.range.toRepresentation.IsSemisimpleRepresentation :=
  (f.codRestrict f.range fun w ↦ ⟨w, rfl⟩).isSemisimpleRepresentation_of_surjective
    fun ⟨_, w, hw⟩ ↦ ⟨w, Subtype.ext ((f.codRestrict_apply_coe _ _ w).trans hw)⟩

/-- An equivalence of representations preserves and reflects semisimplicity. -/
theorem Representation.Equiv.isSemisimpleRepresentation_iff {σ : Representation k G V}
    (e : σ.Equiv ρ) : σ.IsSemisimpleRepresentation ↔ ρ.IsSemisimpleRepresentation :=
  ⟨fun _ ↦ e.toIntertwiningMap.isSemisimpleRepresentation_of_surjective e.surjective,
    fun _ ↦ e.symm.toIntertwiningMap.isSemisimpleRepresentation_of_surjective e.symm.surjective⟩

/-- **Trivial representations are semisimple**, over every field: every subspace is invariant, so
a complementary subspace is an invariant complement. -/
instance Representation.isSemisimpleRepresentation_trivial :
    (Representation.trivial k G V).IsSemisimpleRepresentation where
  exists_isCompl U := by
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl U.toSubmodule
    exact ⟨⟨C, fun _ _ hv ↦ by simpa using hv⟩, Subrepresentation.isCompl_toSubmodule.1 hC⟩

/-- A representation in which every element acts as a power of a fixed semisimple operator `ρ g₀` is
semisimple. -/
theorem Representation.isSemisimpleRepresentation_of_forall_exists_eq_zpow {G : Type*} [Group G]
    {ρ : Representation k G V} {g₀ : G}
    (hs : Module.End.IsSemisimple (ρ g₀)) (h : ∀ g, ∃ n : ℤ, ρ g = ρ (g₀ ^ n)) :
    ρ.IsSemisimpleRepresentation := by
  refine ⟨fun S ↦ ?_⟩
  obtain ⟨T, hT, hST⟩ := Module.End.isSemisimple_iff.1 hs S.toSubmodule
    fun v hv ↦ S.apply_mem_toSubmodule g₀ hv
  -- Since `ρ g₀` is surjective and preserves both `S` and its complement `T`, it maps `T` onto `T`.
  have hS : S.toSubmodule.map (ρ g₀) ≤ S.toSubmodule :=
    Submodule.map_le_iff_le_comap.2 fun _ hv ↦ S.apply_mem_toSubmodule g₀ hv
  have hmap : T ≤ T.map (ρ g₀) :=
    ((le_iff_eq_of_codisjoint_of_disjoint
      (Submodule.codisjoint_map (ρ.apply_bijective g₀).surjective hST.symm.codisjoint)
      (hST.disjoint.mono_left hS)).1 (Submodule.map_le_iff_le_comap.2 hT)).ge
  -- Hence so do all integer powers of `ρ g₀`, as permutations of `V`.
  let π := (MulAction.toPermHom (Module.End k V)ˣ V).comp ρ.toHomUnits
  have hπ (g : G) : ⇑(π g) = ρ g := rfl
  have hbij : Set.BijOn (π g₀) T T := by
    rw [hπ]
    exact ⟨hT, (ρ.apply_bijective g₀).injective.injOn, hmap⟩
  have hz (n : ℤ) : Set.MapsTo (ρ (g₀ ^ n)) T T := by
    rw [← hπ, map_zpow]
    exact (hbij.perm_zpow n).mapsTo
  exact ⟨⟨T, fun g v hv ↦ by obtain ⟨n, hn⟩ := h g; exact hn ▸ hz n hv⟩,
    Subrepresentation.isCompl_toSubmodule.1 hST⟩

/-- **The dual of a finite-dimensional semisimple representation is semisimple.** A
subrepresentation `S` of `σ.dual` is the annihilator of its coannihilator `S°`, a subrepresentation
of `σ`; the annihilator of an invariant complement of `S°` is an invariant complement of `S`. -/
instance Representation.isSemisimpleRepresentation_dual {G : Type*} [Group G]
    [FiniteDimensional k V] {σ : Representation k G V} [σ.IsSemisimpleRepresentation] :
    σ.dual.IsSemisimpleRepresentation := by
  refine ⟨fun S ↦ ?_⟩
  obtain ⟨C, hC⟩ := exists_isCompl S.dualCoannihilator
  refine ⟨C.dualAnnihilator, ?_⟩
  rw [← Subrepresentation.isCompl_toSubmodule, Subrepresentation.toSubmodule_dualAnnihilator]
  have h := Subspace.isCompl_dualAnnihilator (Subrepresentation.isCompl_toSubmodule.2 hC)
  rwa [Subrepresentation.toSubmodule_dualCoannihilator,
    Subspace.dualCoannihilator_dualAnnihilator_eq] at h

open scoped MonoidAlgebra in
/-- **A representation is semisimple exactly when it is the sum of its irreducible
subrepresentations**: the subspaces of its minimal nonzero subrepresentations span it. This is
`sSup_simples_eq_top_iff_isSemisimpleModule` for the module over the group algebra, read across
`Subrepresentation.subrepresentationSubmoduleOrderIso`. -/
theorem Representation.isSemisimpleRepresentation_iff_iSup_atoms_eq_top :
    ρ.IsSemisimpleRepresentation ↔
      ⨆ σ : {σ : Subrepresentation ρ // IsAtom σ}, (σ : Subrepresentation ρ).toSubmodule = ⊤ := by
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  -- The sum of the atoms is itself a subrepresentation `τ`.
  let τ : Subrepresentation ρ :=
    ⟨⨆ σ : {σ : Subrepresentation ρ // IsAtom σ}, (σ : Subrepresentation ρ).toSubmodule,
      fun g w hw ↦ Submodule.iSup_induction _ (motive := fun w ↦ ρ g w ∈ _) hw
        (fun σ _ hx ↦ Submodule.mem_iSup_of_mem σ (σ.val.apply_mem_toSubmodule g hx))
        (by rw [map_zero]; exact zero_mem _)
        fun x y hx hy ↦ by rw [map_add]; exact add_mem hx hy⟩
  have hτ : τ.toSubmodule =
      ⨆ σ : {σ : Subrepresentation ρ // IsAtom σ}, (σ : Subrepresentation ρ).toSubmodule :=
    rfl
  have hle (σ : Subrepresentation ρ) : τ ≤ σ ↔
      sSup {m : Submodule k[G] ρ.asModule | IsSimpleModule k[G] m} ≤ e σ := by
    rw [← Subrepresentation.toSubmodule_le_toSubmodule, sSup_le_iff]
    refine ⟨fun h m hm ↦ ?_, fun h ↦ iSup_le fun σ ↦ Subrepresentation.toSubmodule_le_toSubmodule.2
      (e.le_iff_le.1 <| h _ (Subrepresentation.isSimpleModule_asSubmodule_iff.2 σ.property))⟩
    rw [← e.apply_symm_apply m, e.le_iff_le, ← Subrepresentation.toSubmodule_le_toSubmodule]
    exact le_trans (le_iSup_of_le
      ⟨e.symm m, Subrepresentation.isSimpleModule_asSubmodule_iff.1 hm⟩ le_rfl) h
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule,
    ← sSup_simples_eq_top_iff_isSemisimpleModule, ← hτ,
    ← Subrepresentation.toSubmodule_top (ρ := ρ), Subrepresentation.toSubmodule_injective.eq_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := (hle τ).1 le_rfl
    rwa [h, top_le_iff, map_eq_top_iff] at h'
  · have h' := (hle (e.symm _)).2 (e.apply_symm_apply _).ge
    rw [h, top_le_iff] at h'
    rw [← e.apply_symm_apply (sSup _), h', map_top]

/-- **Maximal subrepresentations separate vectors from zero.** A nonzero vector of a semisimple
representation lies outside some maximal subrepresentation. -/
theorem Subrepresentation.exists_isCoatom_notMem [ρ.IsSemisimpleRepresentation] {w : W}
    (hw : w ≠ 0) : ∃ C : Subrepresentation ρ, IsCoatom C ∧ w ∉ C := by
  have := (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp ‹_›
  -- The intersection of the maximal submodules of a semisimple module is zero.
  have hw' : ρ.asModuleEquiv.symm w ∉ Module.jacobson k[G] ρ.asModule := by
    rwa [IsSemisimpleModule.jacobson_eq_bot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff]
  rw [Module.jacobson, Submodule.mem_sInf] at hw'
  push Not at hw'
  obtain ⟨m, hm, hwm⟩ := hw'
  obtain ⟨C, rfl⟩ := Subrepresentation.subrepresentationSubmoduleOrderIso.surjective m
  refine ⟨C, (OrderIso.isCoatom_iff _ C).1 hm, fun h ↦ hwm ?_⟩
  rw [Subrepresentation.subrepresentationSubmoduleOrderIso_apply,
    Representation.asModuleEquiv_symm_apply]
  exact (Subrepresentation.mem_asSubmodule_iff (σ := C) (v := w)).2 h

/-- An element acts trivially on a semisimple representation exactly when it acts trivially
on every irreducible subrepresentation. -/
theorem Representation.ker_eq_iInf_ker_of_isSemisimpleRepresentation {G : Type*} [Group G]
    (ρ : Representation k G V)
    [ρ.IsSemisimpleRepresentation] :
    ρ.ker = ⨅ S : {S : Subrepresentation ρ // IsAtom S}, S.val.toRepresentation.ker := by
  refine le_antisymm (le_iInf fun S ↦
    S.val.subtype.ker_le_ker_of_injective S.val.subtype_injective) ?_
  intro g hg
  rw [Subgroup.mem_iInf] at hg
  refine MonoidHom.mem_ker.mpr (Submodule.hom_ext_of_iSup_eq_top
    ((isSemisimpleRepresentation_iff_iSup_atoms_eq_top (ρ := ρ)).mp inferInstance) ?_)
  intro S v hv
  exact Subrepresentation.toRepresentation_apply_coe.mp
    (LinearMap.congr_fun (MonoidHom.mem_ker.mp (hg S)) ⟨v, hv⟩)

namespace Subrepresentation

/-- **Equivariant projection onto a subrepresentation.** Every subrepresentation `S` of a
semisimple representation `ρ` has a `G`-equivariant linear projection `P : W → S`. It is the first
component of the splitting of `ρ` along a complement of `S`. -/
theorem exists_equivariant_projection [ρ.IsSemisimpleRepresentation] (S : Subrepresentation ρ) :
    ∃ P : W →ₗ[k] S.toSubmodule, (∀ x : S.toSubmodule, P x = x) ∧
      ∀ g w, (P (ρ g w) : W) = ρ g (P w) := by
  obtain ⟨C, h⟩ := exists_isCompl S
  let e := equivProdOfIsCompl h
  refine ⟨LinearMap.fst k S.toSubmodule C.toSubmodule ∘ₗ e.toLinearMap, fun x ↦ ?_, fun g w ↦ ?_⟩
  · simp [e]
  · have he : e (ρ g w) = S.toRepresentation.prod C.toRepresentation g (e w) :=
      LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) w
    simp [he, toRepresentation_apply]

/-- **Transporting an equivariant projection along a retraction.** Let `i : W → X` and
`r : X → W` be `k`-linear with `r ∘ i = id`, both equivariant for `ρ` on `W` and a family of maps
`τ g` on `X`. If `Q` is a `k`-linear endomorphism of `X` commuting with every `τ g`, fixing `i s`
for `s ∈ S`, and with `r (Q (i w)) ∈ S` for all `w`, then `r ∘ Q ∘ i` is a `G`-equivariant linear
projection of `W` onto `S`. -/
theorem exists_equivariant_projection_of_retract {X : Type*} [AddCommMonoid X] [Module k X]
    (S : Subrepresentation ρ) (τ : G → X → X) (i : W →ₗ[k] X) (r : X →ₗ[k] W) (Q : X →ₗ[k] X)
    (hri : ∀ w, r (i w) = w) (hi : ∀ g w, i (ρ g w) = τ g (i w))
    (hr : ∀ g x, r (τ g x) = ρ g (r x)) (hQ : ∀ g x, Q (τ g x) = τ g (Q x))
    (hQS : ∀ s ∈ S.toSubmodule, Q (i s) = i s) (hrQ : ∀ w, r (Q (i w)) ∈ S.toSubmodule) :
    ∃ P : W →ₗ[k] S.toSubmodule, (∀ x : S.toSubmodule, P x = x) ∧
      ∀ g w, (P (ρ g w) : W) = ρ g (P w) :=
  ⟨(r ∘ₗ Q ∘ₗ i).codRestrict S.toSubmodule hrQ,
    fun x ↦ Subtype.ext (by simp [hQS x x.property, hri]),
    fun g w ↦ by simp [hi, hQ, hr]⟩

/-- **Semisimplicity is the existence of equivariant projections.** A representation is semisimple
exactly when every subrepresentation `S` has a `G`-equivariant linear projection onto it. -/
theorem _root_.Representation.isSemisimpleRepresentation_iff_forall_exists_equivariant_projection :
    ρ.IsSemisimpleRepresentation ↔ ∀ S : Subrepresentation ρ, ∃ P : W →ₗ[k] S.toSubmodule,
      (∀ x : S.toSubmodule, P x = x) ∧ ∀ g w, (P (ρ g w) : W) = ρ g (P w) := by
  refine ⟨fun _ ↦ exists_equivariant_projection, fun h ↦ ⟨fun S ↦ ?_⟩⟩
  obtain ⟨P, hPid, hPG⟩ := h S
  -- The kernel of `P` is invariant, and it is a complement of `S` as `P` is a projection.
  let C : Subrepresentation ρ :=
    ⟨LinearMap.ker P, fun g w hw ↦ by
      rw [LinearMap.mem_ker] at hw ⊢
      exact Subtype.ext (by rw [hPG, hw, ZeroMemClass.coe_zero, map_zero])⟩
  exact ⟨C, isCompl_toSubmodule.mp (LinearMap.isCompl_of_proj hPid)⟩

/-! ### Representations that preserve the weight filtration of a basis -/

section Basis

open Submodule

variable {k G V ι : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

/-- A semisimple representation that preserves the weight filtration of a basis is graded for a
second basis inducing the same weight filtration. -/
theorem _root_.Module.Basis.exists_graded_basis_of_isSemisimpleRepresentation
    {α : Type*} [LinearOrder α] [Finite ι]
    (b : Module.Basis ι k V) (w : ι → α) (ρ : Representation k G V)
    [ρ.IsSemisimpleRepresentation]
    (h : ∀ g i j, w i < w j → b.repr (ρ g (b j)) i = 0) :
    ∃ b' : Module.Basis ι k V, (∀ i j, w i < w j → b.repr (b' j) i = 0) ∧
      ∀ g i j, w i ≠ w j → b'.repr (ρ g (b' j)) i = 0 := by
  classical
  have := Fintype.ofFinite ι
  -- `F m` is the span of the basis vectors of weight above `m`.
  let F (m : α) : Subrepresentation ρ := ⟨span k (b '' {i | m < w i}), fun g _ hv ↦
    (b.map_span_image_le_iff (ρ g)).2
      (fun j hj i hi ↦ h g i j ((not_lt.1 hi).trans_lt hj)) (mem_map_of_mem hv)⟩
  choose C hC using fun m ↦ exists_isCompl (F m)
  -- Project onto the complement of the higher-weight space along that space.
  let q (m : α) : V →ₗ[k] V := (C m).toSubmodule.projection (F m).toSubmodule
    (isCompl_toSubmodule.2 (hC m).symm)
  have hq (m : α) (g : G) (v : V) : q m (ρ g v) = ρ g (q m v) := by
    have he := (Subrepresentation.isIntertwiningMap_projectionOnto (hC m).symm).isIntertwining g v
    simpa [q, ← Submodule.coe_projectionOnto_apply, toRepresentation_apply] using
      congrArg (fun x : (C m).toSubmodule ↦ (x : V)) he
  have hq0 (m : α) (v : V) (hv : v ∈ span k (b '' {i | m < w i})) : q m v = 0 :=
    (Submodule.projection_apply_eq_zero_iff (isCompl_toSubmodule.2 (hC m).symm)).2 hv
  have hqs (m : α) (v : V) : v - q m v ∈ span k (b '' {i | m < w i}) :=
    Submodule.sub_projection_mem (isCompl_toSubmodule.2 (hC m).symm) v
  have hdet : b.det (fun j ↦ q (w j) (b j)) = 1 := by
    rw [b.det_eq_prod_of_sub_smul_mem_span_image_apply_lt
      (OrderDual.toDual ∘ w) (c := 1) fun j ↦ ?_]
    · simp
    · simpa using neg_mem (hqs (w j) (b j))
  obtain ⟨hli, hsp⟩ := b.is_basis_iff_det.2 (hdet ▸ isUnit_one)
  let b' := Module.Basis.mk hli hsp.ge
  have hb' (j : ι) : b' j = q (w j) (b j) := Module.Basis.mk_apply hli hsp.ge j
  refine ⟨b', fun i j hij ↦ ?_, fun g i j hij ↦ ?_⟩
  · have h1 := b.mem_span_image_iff_repr_eq_zero.1 (hqs (w j) (b j)) i hij.not_gt
    have hne : i ≠ j := fun h2 ↦ hij.ne (congrArg w h2)
    rw [map_sub, _root_.sub_apply, b.repr_self, Finsupp.single_eq_of_ne hne, zero_sub,
      neg_eq_zero] at h1
    rw [hb', h1]
  · suffices hmem : ρ g (b' j) ∈ span k (b' '' {l | w l = w j}) from
      b'.mem_span_image_iff_repr_eq_zero.1 hmem i hij
    rw [hb', ← hq, ← b.sum_repr (ρ g (b j)), map_sum]
    refine sum_mem fun l _ ↦ ?_
    rw [map_smul]
    rcases lt_trichotomy (w l) (w j) with hl | hl | hl
    · rw [h g l j hl, zero_smul]
      exact zero_mem _
    · have hl' : q (w j) (b l) = b' l := by rw [hb', hl]
      rw [hl']
      exact smul_mem _ _ (subset_span ⟨l, hl, rfl⟩)
    · rw [hq0 (w j) (b l) (subset_span ⟨l, hl, rfl⟩), smul_zero]
      exact zero_mem _

end Basis


end Subrepresentation

/-- **Semisimplicity depends only on the image of the representation.** If every operator `ρ y`
is some `ρ (f x)`, then `ρ.comp f` is semisimple if and only if `ρ` is: the two representations have
the same invariant subspaces. -/
theorem MonoidHom.isSemisimpleRepresentation_comp_iff_of_range_subset {H K : Type*} [Monoid H]
    [Monoid K] (f : H →* K) (ρ : Representation k K W)
    (hf : Set.range ρ ⊆ Set.range (ρ.comp f)) :
    Representation.IsSemisimpleRepresentation (ρ.comp f) ↔
      Representation.IsSemisimpleRepresentation ρ :=
  OrderIso.complementedLattice_iff (f.resSubrepresentationOrderIso ρ hf)

/-- **Restriction along a surjective homomorphism preserves and reflects semisimplicity.** For
surjective `f`, the representation `ρ.comp f` is semisimple if and only if `ρ` is. -/
@[simp]
theorem MonoidHom.isSemisimpleRepresentation_comp_surjective_iff {H K : Type*} [Monoid H]
    [Monoid K] (f : H →* K) (hf : Function.Surjective f) (ρ : Representation k K W) :
    Representation.IsSemisimpleRepresentation (ρ.comp f) ↔
      Representation.IsSemisimpleRepresentation ρ :=
  f.isSemisimpleRepresentation_comp_iff_of_range_subset ρ (hf.range_comp ρ).ge

/-- **Semisimplicity from a spanning family.** A representation spanned by a family of
subrepresentations, each of which carries a semisimple representation, is semisimple. -/
theorem Representation.isSemisimpleRepresentation_of_iSup_eq_top {ι : Type*}
    {σ : ι → Subrepresentation ρ} (hσ : ∀ i, (σ i).toRepresentation.IsSemisimpleRepresentation)
    (hspan : ⨆ i, (σ i).toSubmodule = ⊤) : ρ.IsSemisimpleRepresentation := by
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  refine isSemisimpleModule_of_isSemisimpleModule_submodule' (p := fun i ↦ (σ i).asSubmodule)
    (fun i ↦ ?_) (Submodule.eq_top_iff'.mpr fun x ↦ ?_)
  · have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp (hσ i)
    exact IsSemisimpleModule.congr (σ i).asModuleEquivAsSubmodule.symm
  · rw [← ρ.asModuleEquiv.symm_apply_apply x, Subrepresentation.mem_iSup_asSubmodule_iff, hspan]
    exact Submodule.mem_top
