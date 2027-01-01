/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteLength
public import TauCeti.RepresentationTheory.Smooth.LocallyAdmissible
import TauCeti.RepresentationTheory.Intertwining.DirectSum
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Kernel
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Torsion-admissible representations

Let `G` be a topological group, `A` a commutative ring, `a ∈ A` and `ρ` a representation of `G`
on an `A`-module `V`. The representation is *torsion-admissible* with respect to `a`
(`Representation.IsTorsionAdmissible a ρ`) when, for every compact open subgroup `U` of `G` and
every `j : ℕ`, the vectors `V^U[a^j]` fixed by `U` and killed by `a^j` form an `A`-module of finite
length. For `A` the integers `𝒪` of a finite extension of `ℚ_p` and `a = p`, or equivalently a
uniformiser of `𝒪` (`Representation.IsTorsionAdmissible.of_dvd_pow`), this is the admissibility of
smooth `p`-power torsion representations of `p`-adic groups used by Colmez, Dospinescu and Nizioł.

It differs from `Representation.IsAdmissible`, which asks every `V^U` to be finitely generated:
for a group with a compact open subgroup, the divisible module `ℚ_p/ℤ_p` with trivial action is
torsion-admissible over `ℤ_p` (`Representation.isTorsionAdmissible_iff_of_isTrivial`) without
being admissible. On smooth representations killed by a fixed power `a^n` with `A ⧸ (a^n)`
Artinian, such as the smooth representations over `𝒪/p^n`, the two notions agree
(`Representation.isTorsionAdmissible_iff_isAdmissible`). Hence, when every `A ⧸ (a^n)` is
Artinian, the cyclic subrepresentations of a smooth `a`-power torsion representation are
torsion-admissible exactly when the representation is locally admissible
(`Representation.isLocallyAdmissible_iff_forall_isTorsionAdmissible`).

## Main definitions

* `Representation.IsTorsionAdmissible a ρ`: every `V^U[a^j]`, for `U` compact open and `j : ℕ`,
  has finite length over `A`.
* `Representation.IntertwiningMap.invariantsInfTorsionByMap`: the linear map `V^U[b] → W^U[b]`
  induced by an intertwining map, injective when the intertwining map is
  (`Representation.IntertwiningMap.invariantsInfTorsionByMap_injective`).

## Main results

* `Representation.IsTorsionAdmissible.of_forall_le`,
  `Representation.IsTorsionAdmissible.of_hasBasis`,
  `Representation.isTorsionAdmissible_iff_of_hasBasis`: it suffices to test a family of subgroups
  refining every compact open subgroup, such as a basis of neighbourhoods of `1`.
* `Representation.IsTorsionAdmissible.of_forall_openNormalSubgroup`: for a compact group it suffices
  that `V^N[a]` has finite length for every open normal subgroup `N`.
* `Representation.IsTorsionAdmissible.of_injective`: torsion admissibility passes back along an
  injective intertwining map, so to subrepresentations
  (`Subrepresentation.isTorsionAdmissible_toRepresentation`), and equivalent representations are
  torsion-admissible together (`Representation.Equiv.isTorsionAdmissible_iff`).
* `Representation.IsTorsionAdmissible.prod`, `Representation.IsTorsionAdmissible.directSum`: finite
  direct sums of torsion-admissible representations are torsion-admissible.
* `Representation.IsTorsionAdmissible.comp`: restriction along a continuous open homomorphism, in
  particular to an open subgroup, preserves torsion admissibility.
* `OpenSubgroup.isTorsionAdmissible_comp_iff`: torsion admissibility can be tested
  after restriction to one open subgroup.
* `Representation.IsTorsionAdmissible.of_dvd_pow`: torsion admissibility for `b` implies it for
  every `a` dividing a power of `b`.
* `Representation.IsTorsionAdmissible.of_isFiniteLength`: a representation on a module of finite
  length is torsion-admissible.
* `Representation.isTorsionAdmissible_iff_of_isTrivial`: for a group with a compact open subgroup,
  a trivial representation is torsion-admissible exactly when every `V[a^j]` has finite length.
* `Representation.isTorsionAdmissible_iff_forall_finite_invariants`,
  `Representation.isTorsionAdmissible_iff_isAdmissible`: on a representation killed by `a^n` with
  `A ⧸ (a^n)` Artinian, torsion admissibility means finitely generated compact open invariants.
* `Representation.isLocallyAdmissible_iff_forall_isTorsionAdmissible`: when every `A ⧸ (a^n)` is
  Artinian, a smooth `a`-power torsion representation is locally admissible exactly when all its
  cyclic subrepresentations are torsion-admissible.

## References

* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum Math. Pi 11 (2023), e16, §1.1.2, p. 10.
* M. Emerton, *Ordinary parts of admissible representations of p-adic reductive groups I.
  Definition and first properties*, Astérisque 331 (2010), 355–402, Definition 2.2.15 and
  Lemma 2.2.16.
-/

public section

open Function

namespace Representation

variable {A G V W : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W] {a : A}
  {ρ : Representation A G V} {σ : Representation A G W}

variable (a ρ) in
/-- A representation of a topological group is *torsion-admissible* with respect to `a` when, for
every compact open subgroup `U` and every `j : ℕ`, the vectors `V^U[a^j]` fixed by `U` and killed
by `a ^ j` form a module of finite length. -/
@[mk_iff]
class IsTorsionAdmissible : Prop where
  isFiniteLength (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) (j : ℕ) :
    IsFiniteLength A ↥(invariants (ρ.comp (U : Subgroup G).subtype) ⊓
      Submodule.torsionBy A V (a ^ j))

namespace IntertwiningMap

omit [TopologicalSpace G] in
/-- The linear map `V^U[b] → W^U[b]` induced by an intertwining map `V → W`, for a subgroup `U`
and `b : A`. -/
noncomputable def invariantsInfTorsionByMap (f : ρ.IntertwiningMap σ) (U : Subgroup G) (b : A) :
    ↥(invariants (ρ.comp U.subtype) ⊓ Submodule.torsionBy A V b) →ₗ[A]
      ↥(invariants (σ.comp U.subtype) ⊓ Submodule.torsionBy A W b) :=
  f.toLinearMap.restrict fun v hv ↦ Submodule.mem_inf.2
    ⟨by simpa using ((f.res U.subtype).invariantsMap ⟨v, (Submodule.mem_inf.1 hv).1⟩).property,
      (Submodule.mem_torsionBy_iff _ _).2 <| by
        rw [← map_smul, (Submodule.mem_torsionBy_iff _ _).1 (Submodule.mem_inf.1 hv).2, map_zero]⟩

omit [TopologicalSpace G] in
@[simp]
theorem coe_invariantsInfTorsionByMap_apply (f : ρ.IntertwiningMap σ) (U : Subgroup G) (b : A)
    (x : ↥(invariants (ρ.comp U.subtype) ⊓ Submodule.torsionBy A V b)) :
    (f.invariantsInfTorsionByMap U b x : W) = f (x : V) :=
  (rfl)

omit [TopologicalSpace G] in
/-- The map induced on `V^U[b]` by an injective intertwining map is injective. -/
theorem invariantsInfTorsionByMap_injective (f : ρ.IntertwiningMap σ) (hf : Injective f)
    (U : Subgroup G) (b : A) : Injective (f.invariantsInfTorsionByMap U b) :=
  fun _ _ h ↦ Subtype.ext (hf (by simpa using congrArg Subtype.val h))

end IntertwiningMap

/-! ### Testing on a family of subgroups -/

/-- **Torsion admissibility on a refining family.** A representation is torsion-admissible as soon
as `V^U[a^j]` has finite length for every member `U` of a family of subgroups refining every
compact open subgroup, since `V^K[a^j]` is a submodule of `V^U[a^j]` for `U ≤ K`. -/
theorem IsTorsionAdmissible.of_forall_le {ι : Type*} {p : ι → Prop} {U : ι → Subgroup G}
    (hU : ∀ K : OpenSubgroup G, IsCompact (K : Set G) → ∃ i, p i ∧ U i ≤ (K : Subgroup G))
    (hfin : ∀ i, p i → ∀ j : ℕ,
      IsFiniteLength A ↥(invariants (ρ.comp (U i).subtype) ⊓ Submodule.torsionBy A V (a ^ j))) :
    IsTorsionAdmissible a ρ := by
  refine ⟨fun K hK j ↦ ?_⟩
  obtain ⟨i, hi, hle⟩ := hU K hK
  have hinv : invariants (ρ.comp (K : Subgroup G).subtype) ⊓ Submodule.torsionBy A V (a ^ j) ≤
      invariants (ρ.comp (U i).subtype) ⊓ Submodule.torsionBy A V (a ^ j) :=
    inf_le_inf_right _ (invariants_comp_subtype_antitone hle)
  exact (hfin i hi j).of_injective (Submodule.inclusion_injective hinv)

/-- **Torsion admissibility on a basis.** A representation is torsion-admissible as soon as
`V^U[a^j]` has finite length for every member `U` of a basis of neighbourhoods of `1` made of
subgroups. -/
theorem IsTorsionAdmissible.of_hasBasis {ι : Type*} {p : ι → Prop} {U : ι → Subgroup G}
    (hU : (nhds (1 : G)).HasBasis p fun i ↦ (U i : Set G))
    (hfin : ∀ i, p i → ∀ j : ℕ,
      IsFiniteLength A ↥(invariants (ρ.comp (U i).subtype) ⊓ Submodule.torsionBy A V (a ^ j))) :
    IsTorsionAdmissible a ρ :=
  of_forall_le (fun K _ ↦ (hU.mem_iff.1 K.mem_nhds_one).imp fun _ ⟨hi, hsub⟩ ↦
    ⟨hi, SetLike.coe_subset_coe.1 hsub⟩) hfin

/-- A representation is torsion-admissible exactly when `V^U[a^j]` has finite length for every
member `U` of a basis of neighbourhoods of `1` made of compact open subgroups. -/
theorem isTorsionAdmissible_iff_of_hasBasis {ι : Type*} {p : ι → Prop} {U : ι → OpenSubgroup G}
    (hU : (nhds (1 : G)).HasBasis p fun i ↦ (U i : Set G))
    (hUc : ∀ i, p i → IsCompact (U i : Set G)) :
    IsTorsionAdmissible a ρ ↔ ∀ i, p i → ∀ j : ℕ,
      IsFiniteLength A
        ↥(invariants (ρ.comp (U i : Subgroup G).subtype) ⊓ Submodule.torsionBy A V (a ^ j)) :=
  ⟨fun h i hi ↦ h.isFiniteLength (U i) (hUc i hi),
    IsTorsionAdmissible.of_hasBasis (U := fun i ↦ (U i : Subgroup G)) hU⟩

/-- **Torsion admissibility for a compact group.** A representation of a compact group is
torsion-admissible with respect to `a` as soon as `V^N[a]` has finite length for every open normal
subgroup `N`. -/
theorem IsTorsionAdmissible.of_forall_openNormalSubgroup [SeparatelyContinuousMul G]
    [CompactSpace G] (h : ∀ N : OpenNormalSubgroup G, IsFiniteLength A
      ↥(invariants (ρ.comp N.toSubgroup.subtype) ⊓ Submodule.torsionBy A V a)) :
    IsTorsionAdmissible a ρ :=
  -- The open normal subgroups are cofinal, and the length of `V^N[a]` bounds that of `V^N[a ^ j]`.
  of_forall_le (p := fun _ : OpenNormalSubgroup G ↦ True) (U := fun N ↦ N.toSubgroup)
    (fun K _ ↦ K.exists_openNormalSubgroup_le.imp fun _ hN ↦ ⟨True.intro, hN.1⟩)
    fun N _ j ↦ Submodule.isFiniteLength_inf_torsionBy_pow (h N) j

/-! ### Subrepresentations, direct sums and restriction -/

/-- Torsion admissibility passes back along an injective intertwining map; in particular a
subrepresentation of a torsion-admissible representation is torsion-admissible. -/
theorem IsTorsionAdmissible.of_injective [IsTorsionAdmissible a σ] (f : ρ.IntertwiningMap σ)
    (hf : Injective f) : IsTorsionAdmissible a ρ :=
  ⟨fun U hU j ↦ (IsTorsionAdmissible.isFiniteLength (ρ := σ) U hU j).of_injective
    (f.invariantsInfTorsionByMap_injective hf U (a ^ j))⟩

/-- A subrepresentation of a torsion-admissible representation is torsion-admissible. -/
instance _root_.Subrepresentation.isTorsionAdmissible_toRepresentation [IsTorsionAdmissible a ρ]
    (ρ' : Subrepresentation ρ) : IsTorsionAdmissible a ρ'.toRepresentation :=
  IsTorsionAdmissible.of_injective ρ'.subtype ρ'.subtype_injective

/-- Equivalent representations are torsion-admissible together. -/
theorem Equiv.isTorsionAdmissible_iff (e : Equiv ρ σ) :
    IsTorsionAdmissible a ρ ↔ IsTorsionAdmissible a σ :=
  ⟨fun _ ↦ IsTorsionAdmissible.of_injective e.symm.toIntertwiningMap e.symm.injective,
    fun _ ↦ IsTorsionAdmissible.of_injective e.toIntertwiningMap e.injective⟩

/-- The direct sum of two torsion-admissible representations is torsion-admissible: `(V × W)^U[b]`
embeds in `V^U[b] × W^U[b]`. -/
instance IsTorsionAdmissible.prod [IsTorsionAdmissible a ρ] [IsTorsionAdmissible a σ] :
    IsTorsionAdmissible a (ρ.prod σ) := by
  refine ⟨fun U hU j ↦ ?_⟩
  refine ((IsTorsionAdmissible.isFiniteLength (ρ := ρ) U hU j).prod
    (IsTorsionAdmissible.isFiniteLength (ρ := σ) U hU j)).of_injective
    (f := ((IntertwiningMap.fst A ρ σ).invariantsInfTorsionByMap U (a ^ j)).prod
      ((IntertwiningMap.snd A ρ σ).invariantsInfTorsionByMap U (a ^ j)))
    fun x y h ↦ Subtype.ext <| Prod.ext (by simpa using congrArg (fun z ↦ (z.1 : V)) h)
      (by simpa using congrArg (fun z ↦ (z.2 : W)) h)

/-- The direct sum of a finite family of torsion-admissible representations is torsion-admissible:
`(⨁ i, V i)^U[b]` embeds in `∏ i, (V i)^U[b]`. -/
instance IsTorsionAdmissible.directSum {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)] (ρ : ∀ i, Representation A G (V i))
    [∀ i, IsTorsionAdmissible a (ρ i)] : IsTorsionAdmissible a (directSum ρ) := by
  classical
  refine ⟨fun U hU j ↦ ?_⟩
  refine (IsFiniteLength.pi fun i ↦
    IsTorsionAdmissible.isFiniteLength (ρ := ρ i) U hU j).of_injective
    (f := LinearMap.pi fun i ↦ (IntertwiningMap.component ρ i).invariantsInfTorsionByMap U (a ^ j))
    fun x y h ↦ Subtype.ext <| DFinsupp.ext fun i ↦ by
      simpa using congrArg Subtype.val (congrFun h i)

/-- The restriction of a torsion-admissible representation along a continuous open homomorphism
is torsion-admissible: the image of a compact open subgroup is a compact open subgroup of `G`. -/
theorem IsTorsionAdmissible.comp [IsTorsionAdmissible a ρ] {H : Type*} [Group H]
    [TopologicalSpace H] {φ : H →* G} (hφ : Continuous φ) (hφo : IsOpenMap φ) :
    IsTorsionAdmissible a (ρ.comp φ) := by
  refine ⟨fun U hU j ↦ ?_⟩
  have hopen : IsOpen ((U : Subgroup H).map φ : Set G) := by
    rw [Subgroup.coe_map]
    exact hφo _ U.isOpen
  have hU' : IsCompact ((U : Subgroup H).map φ : Set G) := by
    rw [Subgroup.coe_map]
    exact hU.image hφ
  rw [invariants_comp_comp_subtype]
  exact IsTorsionAdmissible.isFiniteLength ⟨(U : Subgroup H).map φ, hopen⟩ hU' j

/-- The restriction of a torsion-admissible representation to an open subgroup is
torsion-admissible. -/
instance IsTorsionAdmissible.comp_openSubgroup [IsTorsionAdmissible a ρ] (H : OpenSubgroup G) :
    IsTorsionAdmissible a (ρ.comp (H : Subgroup G).subtype) :=
  IsTorsionAdmissible.comp continuous_subtypeVal H.isOpen.isOpenMap_subtypeVal

/-- **Torsion admissibility is local.** A representation of a topological group is
torsion-admissible if and only if its restriction to one open subgroup is. -/
theorem _root_.OpenSubgroup.isTorsionAdmissible_comp_iff [SeparatelyContinuousMul G]
    (H : OpenSubgroup G) :
    IsTorsionAdmissible a (ρ.comp (H : Subgroup G).subtype) ↔ IsTorsionAdmissible a ρ := by
  refine ⟨fun h ↦ ⟨fun K hK j ↦ ?_⟩, fun _ ↦ inferInstance⟩
  let L : OpenSubgroup H := K.comap (H : Subgroup G).subtype continuous_subtypeVal
  have hL : IsCompact (L : Set H) :=
    H.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hfin := h.isFiniteLength L hL j
  rw [invariants_comp_comp_subtype] at hfin
  have hLK : (L : Subgroup H).map (H : Subgroup G).subtype ≤ K :=
    Subgroup.map_le_iff_le_comap.2 (OpenSubgroup.toSubgroup_comap K _ _).le
  exact hfin.of_injective (Submodule.inclusion_injective
    (inf_le_inf_right _ (invariants_comp_subtype_antitone hLK)))

/-! ### Change of element and basic examples -/

/-- Torsion admissibility with respect to `b` implies it with respect to every `a` dividing a power
of `b`, as `V[a^j] ⊆ V[b^(m * j)]`. For the integers of a finite extension of `ℚ_p`, a uniformiser
and `p` each divide a power of the other, so the two conditions agree. -/
theorem IsTorsionAdmissible.of_dvd_pow {b : A} [IsTorsionAdmissible b ρ] {m : ℕ}
    (h : a ∣ b ^ m) : IsTorsionAdmissible a ρ := by
  refine ⟨fun U hU j ↦ ?_⟩
  have hle : invariants (ρ.comp (U : Subgroup G).subtype) ⊓ Submodule.torsionBy A V (a ^ j) ≤
      invariants (ρ.comp (U : Subgroup G).subtype) ⊓ Submodule.torsionBy A V (b ^ (m * j)) :=
    inf_le_inf_left _ <| Submodule.torsionBy_le_torsionBy_of_dvd _ _ <| by
      rw [pow_mul]
      exact pow_dvd_pow_of_dvd h j
  exact (IsTorsionAdmissible.isFiniteLength (a := b) U hU (m * j)).of_injective
    (Submodule.inclusion_injective hle)

/-- A representation on a module of finite length is torsion-admissible. -/
theorem IsTorsionAdmissible.of_isFiniteLength (h : IsFiniteLength A V) :
    IsTorsionAdmissible a ρ :=
  ⟨fun _ _ _ ↦ h.of_injective (Submodule.injective_subtype _)⟩

/-- A representation on a module with at most one vector, such as the zero representation, is
torsion-admissible. -/
instance IsTorsionAdmissible.of_subsingleton [Subsingleton V] : IsTorsionAdmissible a ρ :=
  .of_isFiniteLength .of_subsingleton

/-- For a group with a compact open subgroup, a trivial representation is torsion-admissible
exactly when every `V[a^j]` has finite length. For instance `ℚ_p/ℤ_p` with trivial action is
torsion-admissible over `ℤ_p`, although it is not finitely generated. -/
theorem isTorsionAdmissible_iff_of_isTrivial [ρ.IsTrivial]
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G)) :
    IsTorsionAdmissible a ρ ↔ ∀ j : ℕ, IsFiniteLength A (Submodule.torsionBy A V (a ^ j)) := by
  have h (U : Subgroup G) (j : ℕ) : invariants (ρ.comp U.subtype) ⊓ Submodule.torsionBy A V (a ^ j)
      = Submodule.torsionBy A V (a ^ j) := by
    rw [inf_eq_right]
    exact fun v _ u ↦ ρ.isTrivial_apply _ v
  refine ⟨fun hρ j ↦ ?_, fun hV ↦ ⟨fun U _ j ↦ ?_⟩⟩
  · obtain ⟨U, hU⟩ := hG
    have := hρ.isFiniteLength U hU j
    rwa [h] at this
  · rw [h]
    exact hV j

/-! ### Comparison with admissibility -/

section Artinian

variable {n : ℕ} [IsArtinianRing (A ⧸ Ideal.span {a ^ n})]

/-- On a representation killed by `a ^ n` with `A ⧸ (a ^ n)` Artinian, torsion admissibility
means that the invariants of every compact open subgroup are finitely generated. -/
theorem isTorsionAdmissible_iff_forall_finite_invariants (hV : Module.IsTorsionBy A V (a ^ n)) :
    IsTorsionAdmissible a ρ ↔ ∀ U : OpenSubgroup G, IsCompact (U : Set G) →
      Module.Finite A (invariants (ρ.comp (U : Subgroup G).subtype)) := by
  refine ⟨fun hρ U hU ↦ ?_, fun hfin ↦ ⟨fun U hU j ↦ ?_⟩⟩
  · -- `V^U = V^U[a^n]` has finite length.
    have h := hρ.isFiniteLength U hU n
    rw [(Module.isTorsionBy_iff_torsionBy_eq_top _).1 hV, inf_top_eq] at h
    have := (isFiniteLength_iff_isNoetherian_isArtinian.1 h).1
    infer_instance
  · -- `V^U` is a finitely generated module over the Artinian ring `A ⧸ (a ^ n)`.
    have := hfin U hU
    have hU : Module.IsTorsionBySet A (invariants (ρ.comp (U : Subgroup G).subtype))
        (Ideal.span {a ^ n}) :=
      (Module.isTorsionBySet_span_singleton_iff (a ^ n)).2 fun v ↦ Subtype.ext (hV (x := v.val))
    exact (TauCeti.isFiniteLength_of_isTorsionBySet hU).of_injective
      (Submodule.inclusion_injective inf_le_left)

/-- On a smooth representation killed by `a ^ n` with `A ⧸ (a ^ n)` Artinian, torsion
admissibility is admissibility. -/
theorem isTorsionAdmissible_iff_isAdmissible [IsSmooth ρ] (hV : Module.IsTorsionBy A V (a ^ n)) :
    IsTorsionAdmissible a ρ ↔ IsAdmissible ρ := by
  rw [isTorsionAdmissible_iff_forall_finite_invariants hV, isAdmissible_iff]
  exact (and_iff_right ‹_›).symm

end Artinian

/-- When every `A ⧸ (a ^ n)` is Artinian, a smooth representation in which every vector is killed
by a power of `a` is locally admissible exactly when the subrepresentation generated by each vector
is torsion-admissible. -/
theorem isLocallyAdmissible_iff_forall_isTorsionAdmissible [IsSmooth ρ]
    (hA : ∀ n : ℕ, IsArtinianRing (A ⧸ Ideal.span {a ^ n})) (hV : ∀ v : V, ∃ n : ℕ, a ^ n • v = 0) :
    IsLocallyAdmissible ρ ↔
      ∀ v : V, IsTorsionAdmissible a (cyclicSubrepresentation ρ v).toRepresentation := by
  rw [isLocallyAdmissible_iff]
  refine forall_congr' fun v ↦ ?_
  obtain ⟨n, hn⟩ := hV v
  have := hA n
  -- `A[G] · v` lies in the subrepresentation of vectors killed by `a ^ n`.
  have hle := cyclicSubrepresentation_le_iff.2 (mem_torsionBySubrepresentation (ρ := ρ).2 hn)
  exact (isTorsionAdmissible_iff_isAdmissible fun w : (cyclicSubrepresentation ρ v).toSubmodule ↦
    Subtype.ext (mem_torsionBySubrepresentation.1 (hle w.property))).symm

end Representation
