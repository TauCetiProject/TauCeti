/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PontryaginDual
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Directed
import TauCeti.Topology.Algebra.Group.Quotient.Limit

/-!
# Pontryagin duality for directed unions and projective limits

If a group is the directed union of open subgroups, its dual identifies with the projective
limit of the duals of those subgroups. The restriction map is a closed embedding, with range
exactly the compatible families of local characters. The compact-open topology agrees with
the inverse limit topology because every compact set lies in one member of the directed open
cover. The proof works also for noncommutative groups, without any assumption of local
compactness or Hausdorffness.

Directed unions of open subgroups and projective limits by compact subgroups are dual to each other
through annihilators.

* If `G` is the directed union of open subgroups `H i`, their annihilators are compact subgroups
  of the dual, directed downwards and with trivial intersection. So the dual is the projective limit
  of its quotients by them
  (`Subgroup.isClosedEmbedding_pi_mk_pontryaginAnnihilator_of_directed`).
* If the `K i` are compact subgroups of a Hausdorff group `G`, directed downwards, their
  annihilators are open subgroups of the dual, directed upwards, and their union is the annihilator
  of the intersection of the `K i` (`Subgroup.pontryaginAnnihilator_iInf_of_directed`). If the
  intersection is trivial, this is the whole dual (`Subgroup.iSup_pontryaginAnnihilator_eq_top`).
  The reason is that the circle has no small subgroups, while the `K i` become arbitrarily close to
  their intersection.

Trivial intersection cannot be omitted for the union to be the whole dual: for the circle and the
constant family `{1, -1}`, the annihilator is the group of even characters.
-/

public section

open Set Filter Topology

namespace PontryaginDual

variable {ι G : Type*} [Group G] [TopologicalSpace G]

/-- Restrict a character to each subgroup in a family. -/
noncomputable def restrictPi (H : ι → Subgroup G) :
    PontryaginDual G →ₜ* (∀ i, PontryaginDual (H i)) where
  toMonoidHom := MonoidHom.pi fun i ↦
    (map (TauCeti.ContinuousMonoidHom.subgroupSubtype (H i))).toMonoidHom
  continuous_toFun := continuous_pi fun _ ↦ (map _).continuous

/-- The coordinates of the restriction map are the duals of the subgroup inclusions. -/
@[simp]
theorem restrictPi_apply (H : ι → Subgroup G) (χ : PontryaginDual G) (i : ι) :
    restrictPi H χ i = map (TauCeti.ContinuousMonoidHom.subgroupSubtype (H i)) χ := (rfl)

private theorem restrictPi_apply_apply (H : ι → Subgroup G) (χ : PontryaginDual G)
    (i : ι) (x : H i) : restrictPi H χ i x = χ x := by
  rw [restrictPi_apply, map_apply, TauCeti.ContinuousMonoidHom.subgroupSubtype_apply]

variable (H : ι → Subgroup G)

/-- Restriction to a family of subgroups generating a dense subgroup determines a character
uniquely. -/
theorem restrictPi_injective (hSup : Dense (↑(⨆ i, H i) : Set G)) :
    Function.Injective (restrictPi H) := by
  intro χ ψ he
  have hle : (⨆ i, H i) ≤ MonoidHom.eqLocus χ.toMonoidHom ψ.toMonoidHom := by
    refine iSup_le fun i x hx ↦ ?_
    -- Membership in the equalizer subgroup is definitionally equality of character values.
    change χ x = ψ x
    simpa only [restrictPi_apply_apply] using
      DFunLike.congr_fun (congrFun he i) (⟨x, hx⟩ : H i)
  exact PontryaginDual.ext (congrFun (Continuous.ext_on hSup (map_continuous χ)
    (map_continuous ψ) hle))

/-- The image of restriction to a directed open cover consists of the compatible families of
characters. Compatibility is tested along every subgroup inclusion. -/
theorem range_restrictPi_of_directed (hdir : Directed (· ≤ ·) H)
    (hopen : ∀ i, IsOpen (H i : Set G)) (hSup : ⨆ i, H i = ⊤) :
    range (restrictPi H) = {ψ | ∀ i j (h : H i ≤ H j),
      map (TauCeti.ContinuousMonoidHom.subgroupInclusion h) (ψ j) = ψ i} := by
  ext ψ
  constructor
  · rintro ⟨χ, rfl⟩
    intro i j h
    ext x
    simp only [map_apply, TauCeti.ContinuousMonoidHom.subgroupInclusion_apply,
      restrictPi_apply_apply, Subgroup.coe_inclusion]
  · intro hψ
    rcases isEmpty_or_nonempty ι with _ | _
    · exact ⟨1, Subsingleton.elim _ _⟩
    have hcover : ⋃ i, (H i : Set G) = univ := by
      rw [← Subgroup.coe_iSup_of_directed hdir, hSup, Subgroup.coe_top]
    have hmem (x : G) : ∃ i, x ∈ H i := iUnion_eq_univ_iff.mp hcover x
    have hcompat (i j : ι) (x : G) (hi : x ∈ H i) (hj : x ∈ H j) :
        ψ i ⟨x, hi⟩ = ψ j ⟨x, hj⟩ := by
      obtain ⟨k, hik, hjk⟩ := hdir i j
      rw [← hψ i k hik, ← hψ j k hjk]
      simp only [map_apply, TauCeti.ContinuousMonoidHom.subgroupInclusion_apply]
      congr 1
    let f : C(G, Circle) := ContinuousMap.liftCover (fun i ↦ (H i : Set G))
      (fun i ↦ ContinuousMap.ofClass (ψ i)) hcompat
      (fun x ↦ (hmem x).imp fun i hi ↦ (hopen i).mem_nhds hi)
    have hf (i : ι) (x : H i) : f x = ψ i x :=
      ContinuousMap.liftCover_coe (S := fun i ↦ (H i : Set G)) x
    let χ : PontryaginDual G :=
      { toMonoidHom := MonoidHom.mk' f (fun x y ↦ by
          obtain ⟨i, hi⟩ := hmem x
          obtain ⟨j, hj⟩ := hmem y
          obtain ⟨k, hik, hjk⟩ := hdir i j
          let x' : H k := ⟨x, hik hi⟩
          let y' : H k := ⟨y, hjk hj⟩
          exact (hf k (x' * y')).trans <| (_root_.map_mul (ψ k) x' y').trans
            (congrArg₂ (· * ·) (hf k x').symm (hf k y').symm))
        continuous_toFun := f.continuous }
    refine ⟨χ, funext fun i ↦ PontryaginDual.ext fun x ↦ ?_⟩
    rw [restrictPi_apply_apply]
    exact hf i x

/-- Restriction induces the compact-open topology on the dual if every compact subset of the
ambient group is contained in some subgroup in the family. -/
theorem isInducing_restrictPi (hcompact : ∀ K : Set G, IsCompact K → ∃ i, K ⊆ H i) :
    IsInducing (restrictPi H) := by
  refine isInducing_iff_nhds.mpr fun χ ↦
    le_antisymm (restrictPi H).continuous.continuousAt.le_comap ?_
  rw [← tendsto_id']
  apply (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).tendsto_nhds_iff.mpr
  apply ContinuousMap.tendsto_nhds_compactOpen.mpr
  intro K hK V hV hχ
  obtain ⟨i, hi⟩ := hcompact K hK
  let L : Set (H i) := Subtype.val ⁻¹' K
  have hL : IsCompact L := IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hi)
  have hLχ : MapsTo (restrictPi H χ i) L V := fun x hx ↦ by
    rw [restrictPi_apply_apply]
    exact hχ hx
  have ht : Tendsto (restrictPi H) (comap (restrictPi H) (𝓝 (restrictPi H χ)))
      (𝓝 (restrictPi H χ)) := Filter.tendsto_comap
  have hn := (tendsto_pi_nhds.mp ht i).eventually
    ((isOpen_setOfPred_mapsTo hL hV).mem_nhds hLχ)
  filter_upwards [hn] with ψ hψ x hx
  -- The compact-open condition evaluates the underlying continuous map of the character.
  change ψ x ∈ V
  simpa only [restrictPi_apply_apply] using hψ (x := ⟨x, hi hx⟩) hx

/-- The dual of a directed union of open subgroups is the projective limit of their Pontryagin
duals. Restriction is an embedding with closed range, described by
`range_restrictPi_of_directed`. -/
theorem isClosedEmbedding_restrictPi_of_directed (hdir : Directed (· ≤ ·) H)
    (hopen : ∀ i, IsOpen (H i : Set G)) (hSup : ⨆ i, H i = ⊤) :
    IsClosedEmbedding (restrictPi H) := by
  have hinj := restrictPi_injective H (by rw [hSup, Subgroup.coe_top]; exact dense_univ)
  refine ⟨⟨?_, hinj⟩, ?_⟩
  · rcases isEmpty_or_nonempty ι with _ | _
    · have : Subsingleton (PontryaginDual G) := hinj.subsingleton
      exact IsInducing.of_subsingleton _
    have hcover : ⋃ i, (H i : Set G) = univ := by
      rw [← Subgroup.coe_iSup_of_directed hdir, hSup, Subgroup.coe_top]
    exact isInducing_restrictPi H fun K hK ↦
      hK.elim_directed_cover (fun i ↦ (H i : Set G)) hopen
        (by rw [hcover]; exact subset_univ _) hdir
  rw [range_restrictPi_of_directed H hdir hopen hSup]
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun h ↦
    isClosed_eq ((map (TauCeti.ContinuousMonoidHom.subgroupInclusion h)).continuous.comp
      (continuous_apply j)) (continuous_apply i)

end PontryaginDual

namespace Subgroup

variable {ι G : Type*} [Group G] [TopologicalSpace G] {H K : ι → Subgroup G} {i₀ : ι}

/-- **The dual of a directed union of open subgroups is a projective limit by compact subgroups.**
Let `G` be the directed union of open subgroups `H i`. Their annihilators are compact subgroups of
the dual of `G`, directed downwards and with trivial intersection, so the dual is the projective
limit of its quotients by them. -/
theorem isClosedEmbedding_pi_mk_pontryaginAnnihilator_of_directed [SeparatelyContinuousMul G]
    (hdir : Directed (· ≤ ·) H) (hopen : ∀ i, IsOpen (H i : Set G)) (hSup : ⨆ i, H i = ⊤) :
    IsClosedEmbedding
        (fun (χ : PontryaginDual G) i ↦ (χ : PontryaginDual G ⧸ (H i).pontryaginAnnihilator)) ∧
      range (fun (χ : PontryaginDual G) i ↦
          (χ : PontryaginDual G ⧸ (H i).pontryaginAnnihilator)) =
        {ψ | ∀ i j (h : (H j).pontryaginAnnihilator ≤ (H i).pontryaginAnnihilator),
          quotientMapOfLE h (ψ j) = ψ i} :=
  QuotientGroup.isClosedEmbedding_pi_mk_of_directed
    (.mono_comp _ (fun _ _ h ↦ pontryaginAnnihilator_anti h) hdir)
    (fun i ↦ isCompact_pontryaginAnnihilator_of_isOpen (hopen i))
    (iInf_pontryaginAnnihilator_eq_bot hSup)

/-- **A character trivial on the intersection is trivial on some member of the family.** Let `K` be
a family of closed subgroups, directed downwards and at least one of them compact. Then every
character in the annihilator of the intersection lies in the annihilator of some `K i`. -/
theorem exists_mem_pontryaginAnnihilator_of_directed (hdir : Directed (· ≥ ·) K)
    (hclosed : ∀ i, IsClosed (K i : Set G)) (hcomp : IsCompact (K i₀ : Set G))
    {χ : PontryaginDual G} (hχ : χ ∈ (⨅ i, K i).pontryaginAnnihilator) :
    ∃ i, χ ∈ (K i).pontryaginAnnihilator := by
  simp only [mem_pontryaginAnnihilator_iff_le_ker] at hχ ⊢
  exact ContinuousMonoidHom.exists_le_ker_of_directed_of_hasNoSmallSubgroups (χ : G →ₜ* Circle)
    Circle.hasNoSmallSubgroups hdir hclosed hcomp hχ

/-- **The annihilator of a directed intersection.** Let `K` be a family of closed subgroups,
directed downwards and at least one of them compact. Then the annihilator of their intersection is
the supremum of their annihilators. See `Subgroup.pontryaginAnnihilator_iSup` for suprema. -/
theorem pontryaginAnnihilator_iInf_of_directed (hdir : Directed (· ≥ ·) K)
    (hclosed : ∀ i, IsClosed (K i : Set G)) (hcomp : IsCompact (K i₀ : Set G)) :
    (⨅ i, K i).pontryaginAnnihilator = ⨆ i, (K i).pontryaginAnnihilator := by
  refine le_antisymm (fun χ hχ ↦ ?_)
    (iSup_le fun i ↦ pontryaginAnnihilator_anti (iInf_le K i))
  obtain ⟨i, hi⟩ := exists_mem_pontryaginAnnihilator_of_directed hdir hclosed hcomp hχ
  exact mem_iSup_of_mem i hi

/-- **The dual of a projective limit by compact subgroups is a directed union.** Let `K` be a family
of closed subgroups, directed downwards, with trivial intersection and at least one of them compact.
Then the annihilators of the `K i` generate the dual of `G`. They are directed upwards, by
`Subgroup.pontryaginAnnihilator_anti`, so the dual is their union; and they are open if the `K i`
are compact, by `Subgroup.isOpen_pontryaginAnnihilator`. -/
theorem iSup_pontryaginAnnihilator_eq_top (hdir : Directed (· ≥ ·) K)
    (hclosed : ∀ i, IsClosed (K i : Set G)) (hcomp : IsCompact (K i₀ : Set G))
    (hinf : ⨅ i, K i = ⊥) : ⨆ i, (K i).pontryaginAnnihilator = ⊤ := by
  rw [← pontryaginAnnihilator_iInf_of_directed hdir hclosed hcomp, hinf, pontryaginAnnihilator_bot]

end Subgroup
