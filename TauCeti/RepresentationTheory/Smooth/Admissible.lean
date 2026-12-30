/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.RepresentationTheory.Smooth.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.MulAction
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Rep.ChangeOfGroup

/-!
# Admissible representations

Let `G` be a topological group, `A` a commutative ring and `ρ` a representation of `G` on an
`A`-module `V`. The representation is *admissible* (`Representation.IsAdmissible`) when it is
smooth and, for every compact open subgroup `U` of `G`, the invariants `V^U` form a finitely
generated `A`-module. Over a field this is Casselman's condition `dim V^U < ∞`. The definition is
meant for locally profinite groups: a group with no compact open subgroup imposes no finiteness.

## Main definitions

* `Representation.IsAdmissible ρ`: `ρ` is smooth and `V^U` is finitely generated for every compact
  open subgroup `U`.

## Main results

* `Representation.IsAdmissible.of_forall_le`: it suffices to check that `V^U` is noetherian for
  the members `U` of a family of subgroups refining every compact open subgroup, since `V^U` is a
  submodule of `V^{U'}` for `U' ≤ U`.
* `Representation.IsAdmissible.of_hasBasis`, `Representation.isAdmissible_iff_of_hasBasis`: over a
  noetherian ring, it suffices to check finite generation of `V^U` for the members `U` of a basis
  of neighbourhoods of `1` made of subgroups.
* `Representation.IsAdmissible.prod`, `Representation.IsAdmissible.directSum`: a direct sum of
  finitely many admissible representations is admissible.
* `Representation.IsAdmissible.comp`: the restriction of an admissible representation along a
  continuous open homomorphism, in particular to an open subgroup
  (`Representation.IsAdmissible.comp_openSubgroup`), is admissible.
* `Representation.IsAdmissible.finite_invariants_of_comp_continuous`,
  `Representation.IsAdmissible.of_comp_isCoinducing`: over a noetherian ring, finiteness of
  invariants descends along continuous homomorphisms when the source has coinitial compact
  open subgroups. For the coinduced topology, smoothness and hence admissibility descend too.
* `Representation.IsAdmissible.comp_of_image_subset`: over a noetherian ring, the restriction
  along a continuous homomorphism `φ : H →* G` is admissible when every compact open subgroup of
  `H` acts by all the operators of some compact open subgroup of `G`.
* `Representation.IsAdmissible.of_injective_of_isNoetherian`: a representation with an injective
  intertwining map to a smooth one whose compact open invariants are noetherian is admissible.
* `Representation.IsAdmissible.of_injective`: over a noetherian ring, a representation with an
  injective intertwining map to an admissible one is admissible; in particular so is every
  subrepresentation of an admissible representation
  (`Subrepresentation.isAdmissible_toRepresentation`, and
  `Representation.IsAdmissible.subrepresentation` for `ρ.subrepresentation W _`).
* `Representation.IsAdmissible.of_exact`: over a noetherian ring, a smooth extension of an
  admissible representation by an admissible representation is admissible.
* `Representation.IsAdmissible.torsionByIdeal`, `Representation.isAdmissible_torsionByIdeal_iff`:
  over a noetherian ring the `I`-torsion of an admissible representation is admissible over
  `A ⧸ I`; when `I` annihilates the module this is equivalent to admissibility over `A`.
* `Representation.Equiv.isAdmissible_iff`: equivalent representations are admissible together.
* `Representation.IsAdmissible.of_subsingleton`, `Representation.IsAdmissible.of_isTrivial`: the
  zero representation, and a trivial representation on a finitely generated module, are
  admissible.
* `Representation.isAdmissible_iff_finite_of_isTrivial`: for a group with a compact open subgroup,
  a trivial representation is admissible exactly when the module is finitely generated.
* `Representation.IsAdmissible.of_isNoetherian`: a smooth representation on a noetherian module
  is admissible.
* `Representation.IsAdmissible.of_forall_not_isCompact`: for a group with no compact open
  subgroup, every smooth representation is admissible.
* `Representation.exists_forall_sum_norm_smoothAverage_le`: over a normed field, the compressions
  `e_C ρ(g)` of the operators of an admissible representation to `V^C` are bounded for `g` in a
  compact set.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, 1995, §0, conditions (a)-(b), p. 2.
* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, 2.1, p. 13.
-/

public section

namespace Representation

variable {A G V W : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
  {ρ : Representation A G V} {σ : Representation A G W}

variable (ρ) in
/-- A representation of a topological group is *admissible* when it is smooth and the invariants
`V^U` of every compact open subgroup `U` form a finitely generated module. -/
class IsAdmissible : Prop extends IsSmooth ρ where
  finite_invariants (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    Module.Finite A (invariants (ρ.comp (U : Subgroup G).subtype))

/-- An admissible representation is smooth and has finitely generated invariants under every
compact open subgroup. -/
theorem isAdmissible_iff :
    IsAdmissible ρ ↔ IsSmooth ρ ∧ ∀ U : OpenSubgroup G, IsCompact (U : Set G) →
      Module.Finite A (invariants (ρ.comp (U : Subgroup G).subtype)) :=
  ⟨fun h ↦ ⟨h.toIsSmooth, h.finite_invariants⟩, fun ⟨_, h₂⟩ ↦ ⟨h₂⟩⟩

/-- **Admissibility on a refining family.** A smooth representation is admissible as soon as
`V^U` is noetherian for every member `U` of a family of subgroups refining every compact open
subgroup. -/
theorem IsAdmissible.of_forall_le [IsSmooth ρ] {ι : Type*} {p : ι → Prop} {U : ι → Subgroup G}
    (hU : ∀ K : OpenSubgroup G, IsCompact (K : Set G) → ∃ i, p i ∧ U i ≤ (K : Subgroup G))
    (hfin : ∀ i, p i → IsNoetherian A (invariants (ρ.comp (U i).subtype))) :
    IsAdmissible ρ := by
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨i, hi, hle⟩ := hU K hK
  have := hfin i hi
  -- A vector fixed by `K` is fixed by its subgroup `U i`.
  have hinv : invariants (ρ.comp (K : Subgroup G).subtype) ≤ invariants (ρ.comp (U i).subtype) :=
    fun v hv ↦ mem_invariants_comp_subtype_iff.2 (hle.trans (mem_invariants_comp_subtype_iff.1 hv))
  exact Module.Finite.of_injective (Submodule.inclusion hinv) (Submodule.inclusion_injective _)

/-- **Admissibility on a basis.** Over a noetherian ring, a smooth representation is admissible as
soon as `V^U` is finitely generated for every member `U` of a basis of neighbourhoods of `1`
made of subgroups. -/
theorem IsAdmissible.of_hasBasis [IsNoetherianRing A] [IsSmooth ρ] {ι : Type*} {p : ι → Prop}
    {U : ι → Subgroup G} (hU : (nhds (1 : G)).HasBasis p fun i ↦ (U i : Set G))
    (hfin : ∀ i, p i → Module.Finite A (invariants (ρ.comp (U i).subtype))) :
    IsAdmissible ρ :=
  of_forall_le (fun K _ ↦ (hU.mem_iff.1 K.mem_nhds_one).imp fun _ ⟨hi, hsub⟩ ↦
    ⟨hi, SetLike.coe_subset_coe.1 hsub⟩) fun i hi ↦ by
      have := hfin i hi
      infer_instance

/-- Over a noetherian ring, a smooth representation is admissible exactly when `V^U` is finitely
generated for every member `U` of a basis of neighbourhoods of `1` made of compact open
subgroups. -/
theorem isAdmissible_iff_of_hasBasis [IsNoetherianRing A] [IsSmooth ρ] {ι : Type*}
    {p : ι → Prop} {U : ι → OpenSubgroup G} (hU : (nhds (1 : G)).HasBasis p fun i ↦ (U i : Set G))
    (hUc : ∀ i, p i → IsCompact (U i : Set G)) :
    IsAdmissible ρ ↔
      ∀ i, p i → Module.Finite A (invariants (ρ.comp (U i : Subgroup G).subtype)) :=
  ⟨fun h i hi ↦ h.finite_invariants (U i) (hUc i hi),
    IsAdmissible.of_hasBasis (U := fun i ↦ (U i : Subgroup G)) hU⟩

/-- Admissibility passes back along an injective intertwining map to a smooth representation
whose invariants under compact open subgroups are noetherian. -/
theorem IsAdmissible.of_injective_of_isNoetherian [IsSmooth σ] (f : ρ.IntertwiningMap σ)
    (hf : Function.Injective f)
    (hσ : ∀ U : OpenSubgroup G, IsCompact (U : Set G) →
      IsNoetherian A (invariants (σ.comp (U : Subgroup G).subtype))) :
    IsAdmissible ρ := by
  have : IsSmooth ρ := IsSmooth.of_injective f hf
  refine ⟨fun U hU ↦ ?_⟩
  have := hσ U hU
  exact Module.Finite.of_injective _
    ((f.res (U : Subgroup G).subtype).invariantsMap_injective (by rwa [IntertwiningMap.coe_res]))

/-- Admissibility passes back along an injective intertwining map over a noetherian ring; in
particular a subrepresentation of an admissible representation is admissible. -/
theorem IsAdmissible.of_injective [IsNoetherianRing A] [IsAdmissible σ] (f : ρ.IntertwiningMap σ)
    (hf : Function.Injective f) : IsAdmissible ρ :=
  of_injective_of_isNoetherian f hf fun U hU ↦ by
    have := IsAdmissible.finite_invariants (ρ := σ) U hU
    infer_instance

/-- A subrepresentation of an admissible representation over a noetherian ring is admissible. -/
instance _root_.Subrepresentation.isAdmissible_toRepresentation [IsNoetherianRing A]
    [IsAdmissible ρ] (ρ' : Subrepresentation ρ) :
    IsAdmissible ρ'.toRepresentation :=
  IsAdmissible.of_injective ρ'.subtype ρ'.subtype_injective

/-- **Extensions of admissible representations.** Over a noetherian ring, a smooth
representation is admissible when it sits in a left exact sequence `0 → V₁ → V → V₃` of
representations with `V₁` and `V₃` admissible. -/
theorem IsAdmissible.of_exact [IsNoetherianRing A] {U : Type*} [AddCommGroup U] [Module A U]
    {τ : Representation A G U} [IsAdmissible τ] [IsAdmissible σ] [IsSmooth ρ]
    (f : τ.IntertwiningMap ρ) (g : ρ.IntertwiningMap σ) (hf : Function.Injective f)
    (hfg : Function.Exact f g) : IsAdmissible ρ := by
  refine ⟨fun K hK ↦ ?_⟩
  have := IsAdmissible.finite_invariants (ρ := τ) K hK
  have := IsAdmissible.finite_invariants (ρ := σ) K hK
  let f' := (f.res (K : Subgroup G).subtype).invariantsMap
  let g' := (g.res (K : Subgroup G).subtype).invariantsMap
  -- A `K`-invariant vector in the kernel of `g` is the image of a `K`-invariant vector, because
  -- `f` is injective.
  have hrange : LinearMap.range f' = LinearMap.ker g' := by
    ext x
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨y, rfl⟩
      ext
      simp [f', g', hfg.apply_apply_eq_zero]
    · obtain ⟨y, hy⟩ := (hfg (x : V)).1 (by simpa [g'] using congrArg Subtype.val hx)
      refine ⟨⟨y, fun k ↦ hf ?_⟩, Subtype.ext (by simpa [f'] using hy)⟩
      simpa [f.isIntertwining, hy] using x.property k
  have := isNoetherian_of_range_eq_ker f' g' hrange
  infer_instance

/-- The restriction of an admissible representation over a noetherian ring to an invariant
submodule is admissible. -/
instance IsAdmissible.subrepresentation [IsNoetherianRing A] [IsAdmissible ρ]
    (W : Submodule A V) (le_comap : ∀ g, W ≤ W.comap (ρ g)) :
    IsAdmissible (ρ.subrepresentation W le_comap) :=
  IsAdmissible.of_injective (σ := ρ) ⟨W.subtype, fun _ ↦ rfl⟩ W.injective_subtype

/-- An admissible representation transfers admissibility along an equivalence. -/
private theorem IsAdmissible.of_equiv [IsAdmissible ρ] (e : Equiv ρ σ) : IsAdmissible σ := by
  have : IsSmooth σ := (e.isSmooth_iff).1 inferInstance
  refine ⟨fun U hU ↦ ?_⟩
  have := IsAdmissible.finite_invariants (ρ := ρ) U hU
  exact Module.Finite.equiv (e.res (U : Subgroup G).subtype).invariantsLinearEquiv

/-- Equivalent representations are admissible together. -/
theorem Equiv.isAdmissible_iff (e : Equiv ρ σ) : IsAdmissible ρ ↔ IsAdmissible σ :=
  ⟨fun _ ↦ IsAdmissible.of_equiv e, fun _ ↦ IsAdmissible.of_equiv e.symm⟩

/-- The restriction of an admissible representation along a continuous open homomorphism is
admissible: the image of a compact open subgroup is a compact open subgroup of `G`. -/
theorem IsAdmissible.comp [IsAdmissible ρ] {H : Type*} [Group H] [TopologicalSpace H]
    {φ : H →* G} (hφ : Continuous φ) (hφo : IsOpenMap φ) : IsAdmissible (ρ.comp φ) := by
  have : IsSmooth (ρ.comp φ) := IsSmooth.comp hφ
  refine ⟨fun U hU ↦ ?_⟩
  have hopen : IsOpen ((U : Subgroup H).map φ : Set G) := by
    rw [Subgroup.coe_map]
    exact hφo _ U.isOpen
  let U' : OpenSubgroup G := ⟨(U : Subgroup H).map φ, hopen⟩
  have hU' : IsCompact ((U : Subgroup H).map φ : Set G) := by
    rw [Subgroup.coe_map]
    exact hU.image hφ
  have := IsAdmissible.finite_invariants (ρ := ρ) U' hU'
  rw [invariants_comp_comp_subtype]
  exact this

/-- Suppose the pullback along a continuous homomorphism is admissible and every
open subgroup of the source contains a compact open subgroup. Over a noetherian
coefficient ring, the invariants of any open subgroup of the target are finitely
generated, even when the subgroup is not compact. -/
theorem IsAdmissible.finite_invariants_of_comp_continuous [IsNoetherianRing A]
    {H : Type*} [Group H] [TopologicalSpace H] {φ : H →* G} (hφ : Continuous φ)
    [IsAdmissible (ρ.comp φ)] (hH : IsCoinitial {B : OpenSubgroup H | IsCompact (B : Set H)})
    (U : OpenSubgroup G) :
    Module.Finite A (invariants (ρ.comp U.toSubgroup.subtype)) := by
  obtain ⟨B, hB, hBU⟩ := hH (U.comap φ hφ)
  have := IsAdmissible.finite_invariants (ρ := ρ.comp φ) B hB
  have hinv : invariants (ρ.comp U.toSubgroup.subtype) ≤
      invariants ((ρ.comp φ).comp B.toSubgroup.subtype) := by
    rw [invariants_comp_comp_subtype]
    exact invariants_comp_subtype_antitone
      (Subgroup.map_le_iff_le_comap.mpr (OpenSubgroup.toSubgroup_le.mpr hBU))
  exact Module.Finite.of_injective (Submodule.inclusion hinv) (Submodule.inclusion_injective _)

/-- Admissibility descends through a homomorphism inducing the coinduced topology
when the coefficients are noetherian and compact open subgroups of the source
are coinitial among open subgroups. -/
theorem IsAdmissible.of_comp_isCoinducing [IsNoetherianRing A] {H : Type*}
    [Group H] [TopologicalSpace H] {φ : H →* G} (hφ : Topology.IsCoinducing φ)
    [IsAdmissible (ρ.comp φ)] (hH : IsCoinitial {B : OpenSubgroup H | IsCompact (B : Set H)}) :
    IsAdmissible ρ :=
  isAdmissible_iff.mpr ⟨IsSmooth.of_comp_isCoinducing hφ,
    fun U _ ↦ finite_invariants_of_comp_continuous (ρ := ρ) hφ.continuous hH U⟩

/-- Admissibility is unchanged by a topological isomorphism of acting groups. -/
@[simp]
theorem isAdmissible_comp_continuousMulEquiv_iff {H : Type*} [Group H] [TopologicalSpace H]
    (e : H ≃ₜ* G) : IsAdmissible (ρ.comp ((e : H ≃* G) : H →* G)) ↔ IsAdmissible ρ := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ IsAdmissible.comp e.continuous e.toHomeomorph.isOpenMap⟩
  have h := IsAdmissible.comp (ρ := ρ.comp ((e : H ≃* G) : H →* G)) (φ := e.symm.toMonoidHom)
    e.symm.continuous e.symm.toHomeomorph.isOpenMap
  have he : (ρ.comp ((e : H ≃* G) : H →* G)).comp e.symm.toMonoidHom = ρ :=
    MonoidHom.ext fun x ↦ by simp
  rwa [he] at h

/-- Over a noetherian ring, the restriction of an admissible representation along a continuous
homomorphism `φ : H →* G` is admissible when each compact open subgroup `J` of `H` acts through
`ρ` by all the operators of some compact open subgroup `U` of `G`: then `V^J` is a submodule of
the finitely generated `V^U`. This covers maps that are not open, such as the inclusion of `SL n` in
`GL n`, where `U` is found inside the product of `J` with central elements acting trivially. -/
theorem IsAdmissible.comp_of_image_subset [IsNoetherianRing A] [IsAdmissible ρ] {H : Type*}
    [Group H] [TopologicalSpace H] {φ : H →* G} (hφ : Continuous φ)
    (h : ∀ J : OpenSubgroup H, IsCompact (J : Set H) →
      ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧ ρ '' (U : Set G) ⊆ ρ.comp φ '' (J : Set H)) :
    IsAdmissible (ρ.comp φ) := by
  have : IsSmooth (ρ.comp φ) := IsSmooth.comp hφ
  refine ⟨fun J hJ ↦ ?_⟩
  obtain ⟨U, hU, hUJ⟩ := h J hJ
  have := IsAdmissible.finite_invariants (ρ := ρ) U hU
  -- A vector fixed by `J` is fixed by every operator `ρ g`, `g ∈ U`.
  have hinv : invariants ((ρ.comp φ).comp (J : Subgroup H).subtype) ≤
      invariants (ρ.comp (U : Subgroup G).subtype) := by
    intro v hv
    rw [mem_invariants] at hv ⊢
    intro g
    obtain ⟨j, hj, hjg⟩ := hUJ ⟨g, g.property, rfl⟩
    simpa [← hjg] using hv ⟨j, hj⟩
  exact Module.Finite.of_injective (Submodule.inclusion hinv) (Submodule.inclusion_injective _)

/-- The restriction of an admissible representation to an open subgroup is admissible. -/
instance IsAdmissible.comp_openSubgroup [IsAdmissible ρ] (H : OpenSubgroup G) :
    IsAdmissible (ρ.comp (H : Subgroup G).subtype) :=
  IsAdmissible.comp continuous_subtypeVal H.isOpen.isOpenMap_subtypeVal

/-- The direct sum of two admissible representations is admissible: the invariants of a direct
sum are the product of the invariants. -/
instance IsAdmissible.prod [IsAdmissible ρ] [IsAdmissible σ] :
    IsAdmissible (ρ.prod σ) := by
  refine ⟨fun U hU ↦ ?_⟩
  have h₁ := IsAdmissible.finite_invariants (ρ := ρ) U hU
  have h₂ := IsAdmissible.finite_invariants (ρ := σ) U hU
  rw [Module.Finite.iff_fg] at h₁ h₂ ⊢
  rw [prod_comp, invariants_prod]
  exact h₁.prod h₂

/-- The direct sum of a finite family of admissible representations is admissible: its
invariants correspond to the product of the invariants. -/
instance IsAdmissible.directSum {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)] (ρ : ∀ i, Representation A G (V i))
    [∀ i, IsAdmissible (ρ i)] : IsAdmissible (directSum ρ) := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun U hU ↦ ?_⟩
  have := fun i ↦ IsAdmissible.finite_invariants (ρ := ρ i) U hU
  rw [Module.Finite.iff_fg, directSum_comp, invariants_directSum,
    Submodule.comap_equiv_eq_map_symm]
  exact (Submodule.fg_pi fun i ↦ Module.Finite.iff_fg.1 (this i)).map _

/-- A representation on a module with at most one vector, such as the zero representation, is
admissible. -/
instance IsAdmissible.of_subsingleton [Subsingleton V] : IsAdmissible ρ :=
  ⟨fun _ _ ↦ inferInstance⟩

/-- A trivial representation on a finitely generated module is admissible. -/
instance IsAdmissible.of_isTrivial [ρ.IsTrivial] [Module.Finite A V] : IsAdmissible ρ :=
  ⟨fun U _ ↦ by
    rw [Module.Finite.iff_fg, invariants_eq_top]
    exact Module.finite_def.1 inferInstance⟩

/-- A smooth representation on a noetherian module, such as a finitely generated module over a
noetherian ring, is admissible: each `V^U` is a submodule of the noetherian module `V`. -/
instance IsAdmissible.of_isNoetherian [IsNoetherian A V] [IsSmooth ρ] :
    IsAdmissible ρ :=
  ⟨fun _ _ ↦ inferInstance⟩

section IdealTorsion

open Submodule

variable (I : Ideal A)

/-- The inclusion of the `K`-invariant `I`-torsion vectors into the `K`-invariant vectors. -/
private def invariantsTorsionByIdealToInvariants (K : Subgroup G) :
    invariants ((ρ.torsionByIdeal I).comp K.subtype) →ₗ[A] invariants (ρ.comp K.subtype) where
  toFun x := ⟨(x : torsionBySet A V I), fun k ↦ by simpa [Subtype.ext_iff] using x.property k⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [TopologicalSpace G] in
private theorem injective_invariantsTorsionByIdealToInvariants (K : Subgroup G) :
    Function.Injective (invariantsTorsionByIdealToInvariants (ρ := ρ) I K) :=
  fun _ _ h ↦ Subtype.ext <| Subtype.ext <|
    congrArg (fun z : invariants (ρ.comp K.subtype) ↦ (z : V)) h

omit [TopologicalSpace G] in
/-- When `I` annihilates `V`, every `K`-invariant vector is `I`-torsion, so the `K`-invariant
`I`-torsion vectors are all the `K`-invariant vectors. -/
private noncomputable def invariantsTorsionByIdealEquivInvariants
    (hI : I ≤ Module.annihilator A V) (K : Subgroup G) :
    invariants ((ρ.torsionByIdeal I).comp K.subtype) ≃ₗ[A] invariants (ρ.comp K.subtype) :=
  LinearEquiv.ofBijective (invariantsTorsionByIdealToInvariants I K)
    ⟨injective_invariantsTorsionByIdealToInvariants I K, fun x ↦ by
      have hx : (x : V) ∈ torsionBySet A V I :=
        torsionBySet_eq_top_of_subset_annihilator hI ▸ mem_top
      refine ⟨⟨⟨x, hx⟩, fun k ↦ Subtype.ext ?_⟩, Subtype.ext ?_⟩
      · simpa using x.property k
      · simp [invariantsTorsionByIdealToInvariants]⟩

omit [TopologicalSpace G] in
private theorem finite_invariants_torsionByIdeal_iff (K : Subgroup G) :
    Module.Finite (A ⧸ I) (invariants ((ρ.torsionByIdeal I).comp K.subtype)) ↔
      Module.Finite A (invariants ((ρ.torsionByIdeal I).comp K.subtype)) :=
  ⟨fun _ ↦ Module.Finite.trans (A ⧸ I) _, fun _ ↦ Module.Finite.of_restrictScalars_finite A _ _⟩

/-- Over a noetherian ring, the vectors of an admissible representation killed by an ideal `I`
form an admissible representation over `A ⧸ I`. -/
instance IsAdmissible.torsionByIdeal [IsNoetherianRing A] [IsAdmissible ρ] :
    IsAdmissible (ρ.torsionByIdeal I) := by
  refine ⟨fun K hK ↦ ?_⟩
  have := IsAdmissible.finite_invariants (ρ := ρ) K hK
  rw [finite_invariants_torsionByIdeal_iff]
  exact Module.Finite.of_injective _ (injective_invariantsTorsionByIdealToInvariants I _)

/-- When `I` annihilates `V`, so that every vector is `I`-torsion, the representation on the
`I`-torsion is admissible over `A ⧸ I` exactly when `ρ` is admissible over `A`. -/
theorem isAdmissible_torsionByIdeal_iff (hI : I ≤ Module.annihilator A V) :
    IsAdmissible (ρ.torsionByIdeal I) ↔ IsAdmissible ρ := by
  simp only [isAdmissible_iff, ρ.isSmooth_torsionByIdeal_iff I hI,
    finite_invariants_torsionByIdeal_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun K _ ↦
    Module.Finite.equiv_iff (invariantsTorsionByIdealEquivInvariants I hI (K : Subgroup G))

end IdealTorsion

/-- For a group with no compact open subgroup the finiteness condition of admissibility is empty,
so every smooth representation is admissible. -/
theorem IsAdmissible.of_forall_not_isCompact [IsSmooth ρ]
    (hG : ∀ U : OpenSubgroup G, ¬IsCompact (U : Set G)) : IsAdmissible ρ :=
  ⟨fun U hU ↦ (hG U hU).elim⟩

/-- For a group with a compact open subgroup, a trivial representation is admissible exactly when
the module is finitely generated. -/
theorem isAdmissible_iff_finite_of_isTrivial [ρ.IsTrivial]
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G)) :
    IsAdmissible ρ ↔ Module.Finite A V := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨U, hU⟩ := hG
  have := h.finite_invariants U hU
  rw [Module.Finite.iff_fg, invariants_eq_top] at this
  exact Module.finite_def.2 this

/-! ### Compressions to the invariants -/

section Compression

open Module TauCeti

variable {k G V : Type*} [NormedField k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module k V] (ρ : Representation k G V)

/-- **Compressions to the invariants are bounded on compact sets.** Let `ρ` be admissible, `C` a
compact open subgroup with averaging projector `e_C`, and `K` a compact subset of the group. There
are vectors `x i` spanning `V^C` and a constant `B` such that, for every linear form `φ` and every
`g ∈ K`, the sum of the `‖φ (e_C ρ(g) (x i))‖` is at most `B` times the sum of the `‖φ (x i)‖`. For
every `v ∈ V^C`, `‖φ v‖` is at most a constant times this last sum. -/
theorem exists_forall_sum_norm_smoothAverage_le [IsAdmissible ρ] (C : OpenSubgroup G)
    [CompactSpace (C : Subgroup G)] (hC : HasUnitProOrder k (C : Subgroup G)) {K : Set G}
    (hK : IsCompact K) :
    ∃ (d : ℕ) (x : Fin d → V) (B : ℝ), 0 ≤ B ∧ (∀ i, ∀ c ∈ C, ρ c (x i) = x i) ∧
      (∀ v, (∀ c ∈ C, ρ c v = v) → ∃ A : ℝ, 0 ≤ A ∧ ∀ φ : Dual k V, ‖φ v‖ ≤ A * ∑ i, ‖φ (x i)‖) ∧
      ∀ φ : Dual k V, ∀ g ∈ K,
        ∑ i, ‖φ (smoothAverage (ρ.comp (C : Subgroup G).subtype) hC (ρ g (x i)))‖ ≤
          B * ∑ i, ‖φ (x i)‖ := by
  set σ := ρ.comp (C : Subgroup G).subtype
  have : Module.Finite k (invariants σ) :=
    IsAdmissible.finite_invariants C (isCompact_iff_compactSpace.2 ‹_›)
  -- The sum `N w` of the coordinates of `w ∈ V^C` in a basis bounds every linear form at `w`.
  let e := finBasis k (invariants σ)
  let N (w : invariants σ) : ℝ := ∑ j, ‖e.repr w j‖
  have hN0 (w) : 0 ≤ N w := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hN (φ : Dual k V) (w : invariants σ) : ‖φ w‖ ≤ N w * ∑ j, ‖φ (e j)‖ := by
    conv_lhs => rw [← e.sum_repr w]
    rw [Submodule.coe_sum, map_sum, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j _ ↦ ?_
    rw [Submodule.coe_smul, map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j ↦ ‖φ (e j)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)) (norm_nonneg _)
  let P (g : G) (i) : invariants σ :=
    ⟨smoothAverage σ hC (ρ g (e i)), smoothAverage_apply_mem_invariants _ _ _⟩
  have hcont : Continuous fun g ↦ ∑ i, N (P g i) :=
    continuous_finsetSum _ fun i _ ↦
      ((ρ.isLocallyConstant_orbit (e i : V)).comp fun w ↦
        N ⟨smoothAverage σ hC w, smoothAverage_apply_mem_invariants _ _ _⟩).continuous
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨_, fun i ↦ e i, max B 0, le_max_right _ _, fun i c hc ↦ (e i).property ⟨c, hc⟩,
    fun v hv ↦ ⟨N ⟨v, fun c ↦ hv c c.property⟩, hN0 _, fun φ ↦ hN φ ⟨v, _⟩⟩, fun φ g hg ↦ ?_⟩
  calc _ ≤ (∑ i, N (P g i)) * ∑ j, ‖φ (e j)‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ ↦ hN φ (P g i)
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((hB g hg).trans (le_max_left _ _)))
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

end Compression

end Representation
