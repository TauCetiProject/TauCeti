/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Algebra.Group.Extension
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
public import TauCeti.Topology.Algebra.PontryaginDual.Functoriality
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.GroupTheory.Divisible.Extension
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Circle.Arc
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Exactness of Pontryagin duality for locally profinite groups

A circle-valued character extends along an embedding into a nonarchimedean abelian group.
The character kills the preimage of some open subgroup. Divisibility of the circle then
extends the character in the discrete quotient by that subgroup.

For a locally compact nonarchimedean abelian group, one can use a compact open subgroup.
The dual restriction sends its annihilator onto the annihilator of its preimage. The former
is compact and open, and the latter is open, so restriction is an open quotient map.
Together with descent through open surjections, this gives dual exactness, in particular
for profinite abelian groups and for discrete abelian groups.

## Main results

* `PontryaginDual.surjective_map_of_isInducing` — extension along a homomorphism that induces
  the topology on its domain.
* `PontryaginDual.isOpenQuotientMap_map_of_isClosedEmbedding` — openness of dual restriction.
* `PontryaginDual.isClosedEmbedding_map_of_isOpenQuotientMap` — precomposition with an
  open surjection from a weakly locally compact group is a closed embedding.
* `PontryaginDual.isSES_map_of_nonarchimedean` — duals of strict short exact sequences.

## References

* W. Rudin, *Fourier Analysis on Groups*, Interscience (1962), §2.1.
-/

public section

open Function Set Topology TauCeti

open scoped Topology

namespace PontryaginDual

variable {A B C : Type*} [Group A] [CommGroup B] [Group C]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

/-- A circle-valued character is trivial on every subgroup contained in a suitable
neighbourhood of the identity. -/
theorem exists_mem_nhds_one_forall_le_ker (χ : PontryaginDual A) :
    ∃ U ∈ 𝓝 (1 : A), ∀ S : Subgroup A, (S : Set A) ⊆ U → S ≤ χ.ker := by
  let V := Circle.centeredArc (Real.pi / 2)
  have hV : (1 : A) ∈ χ ⁻¹' V := by
    rw [mem_preimage, _root_.map_one]
    exact Circle.one_mem_centeredArc (by positivity)
  refine ⟨χ ⁻¹' V, ((Circle.isOpen_centeredArc _).preimage χ.continuous).mem_nhds hV,
    fun S hS ↦ ?_⟩
  have hχ : χ ∈ (S.pontryaginAnnihilator : Set (PontryaginDual A)) := by
    rw [Subgroup.coe_pontryaginAnnihilator_eq_setOf_mapsTo]
    exact hS
  exact Subgroup.mem_pontryaginAnnihilator_iff_le_ker.mp hχ

/-- Continuous characters of a nonarchimedean group have open kernel. -/
theorem isOpen_ker_of_nonarchimedean [NonarchimedeanGroup A]
    (χ : PontryaginDual A) : IsOpen (χ.ker : Set A) := by
  obtain ⟨U, hU, hker⟩ := χ.exists_mem_nhds_one_forall_le_ker
  obtain ⟨N, hN⟩ := NonarchimedeanGroup.is_nonarchimedean U hU
  exact Subgroup.isOpen_mono (hker N.toSubgroup hN) N.isOpen

section Extension

variable [SeparatelyContinuousMul B] {f : A →ₜ* B}

/-- A character trivial on the preimage of an open subgroup extends over the discrete quotient
by that subgroup. -/
private theorem exists_map_eq_of_comap_le_ker (N : OpenSubgroup B) (χ : PontryaginDual A)
    (hχ : N.toSubgroup.comap f.toMonoidHom ≤ χ.ker) :
    ∃ ψ : PontryaginDual B, map f ψ = χ ∧ N.toSubgroup ≤ ψ.ker := by
  let q := N.toSubgroup.quotientMkContinuousMonoidHom
  have hker : (q.toMonoidHom.comp f.toMonoidHom).ker ≤ χ.ker := by
    rwa [← MonoidHom.comap_ker, N.toSubgroup.ker_quotientMkContinuousMonoidHom]
  obtain ⟨ψ, hψ⟩ := (MonoidHom.exists_comp_eq_iff_ker_le_ker_of_rootableBy
    (q.toMonoidHom.comp f.toMonoidHom) χ.toMonoidHom).2 hker
  let ψ' : PontryaginDual (B ⧸ N.toSubgroup) := ⟨ψ, continuous_of_discreteTopology⟩
  refine ⟨map q ψ', PontryaginDual.ext fun a ↦ ?_, fun b hb ↦ ?_⟩
  · exact DFunLike.congr_fun hψ a
  · have hqb : q b = 1 := by
      simpa only [q, Subgroup.quotientMkContinuousMonoidHom_apply] using
        (QuotientGroup.eq_one_iff b).mpr hb
    rw [MonoidHom.mem_ker]
    exact (map_apply q ψ' b).trans (hqb ▸ _root_.map_one ψ')

omit [SeparatelyContinuousMul B] in
/-- If a homomorphism into a nonarchimedean abelian group induces the topology on its domain,
every continuous character of the domain extends along it. -/
theorem surjective_map_of_isInducing [NonarchimedeanGroup B] (hf : IsInducing f) :
    Surjective (map f) := by
  intro χ
  obtain ⟨U, hU, hker⟩ := χ.exists_mem_nhds_one_forall_le_ker
  rw [hf.nhds_eq_comap, Filter.mem_comap] at hU
  have hf1 : f (1 : A) = 1 := _root_.map_one f
  rw [hf1] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨N, hN⟩ := NonarchimedeanGroup.is_nonarchimedean V hV
  obtain ⟨ψ, hψ, _⟩ := exists_map_eq_of_comap_le_ker (f := f) N χ
    (hker _ fun a ha ↦ hVU (hN ha))
  exact ⟨ψ, hψ⟩

end Extension

/-- The dual of an open surjection from a weakly locally compact group is a closed embedding.
Compact subsets of the target are covered by images of compact sets from the source. -/
theorem isClosedEmbedding_map_of_isOpenQuotientMap {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [SeparatelyContinuousMul G]
    [WeaklyLocallyCompactSpace G] {g : G →ₜ* H} (hg : IsOpenQuotientMap g) :
    IsClosedEmbedding (map g) := by
  let e := ContinuousMulEquiv.quotientKerEquivOfSurjective g.toMonoidHom
    (hg.isQuotientMap.isStrictMap) hg.surjective
  let q := g.ker.quotientMkContinuousMonoidHom
  have heq :
      (map g : PontryaginDual H → PontryaginDual G) = map q ∘ e.pontryaginDual := by
    funext χ
    apply PontryaginDual.ext
    intro x
    simp [q, e]
  rw [heq]
  refine (g.ker.isClosedEmbedding_pontryaginDualMap_quotientMk ?_).comp
    e.pontryaginDual.toHomeomorph.isClosedEmbedding
  intro K hK
  exact (QuotientGroup.isOpenMap_coe (N := g.ker)).exists_isCompact_subset_image hK
    (by rw [QuotientGroup.mk_surjective.range_eq]; exact subset_univ K)


section OpenRestriction

variable [SeparatelyContinuousMul B] {f : A →ₜ* B}

/-- Restriction from the annihilator of an open subgroup onto the annihilator of its preimage. -/
private theorem image_pontryaginAnnihilator (N : OpenSubgroup B) :
    map f '' (N.toSubgroup.pontryaginAnnihilator : Set (PontryaginDual B)) =
      ((N.toSubgroup.comap f.toMonoidHom).pontryaginAnnihilator : Set (PontryaginDual A)) := by
  ext χ
  simp only [Set.mem_image, SetLike.mem_coe, Subgroup.mem_pontryaginAnnihilator_iff_le_ker]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩ a ha
    exact hψ ha
  · intro hχ
    obtain ⟨ψ, hψ, hN⟩ := exists_map_eq_of_comap_le_ker N χ hχ
    exact ⟨ψ, hN, hψ⟩

/-- The annihilator of an open subgroup is compact. -/
theorem _root_.Subgroup.isCompact_pontryaginAnnihilator_of_isOpen
    {N : Subgroup B} (hN : IsOpen (N : Set B)) :
    IsCompact (N.pontryaginAnnihilator : Set (PontryaginDual B)) := by
  have : DiscreteTopology (B ⧸ N) := QuotientGroup.discreteTopology hN
  rw [← N.range_pontryaginDualMap_quotientMk]
  exact isCompact_range (map N.quotientMkContinuousMonoidHom).continuous

omit [SeparatelyContinuousMul B] in
/-- The dual of a closed embedding into a weakly locally compact nonarchimedean abelian group is
an open quotient map. -/
theorem isOpenQuotientMap_map_of_isClosedEmbedding
    [WeaklyLocallyCompactSpace B] [NonarchimedeanGroup B] (hf : IsClosedEmbedding f) :
    IsOpenQuotientMap (map f) := by
  refine { surjective := surjective_map_of_isInducing hf.isEmbedding.isInducing
           continuous := (map f).continuous
           isOpenMap := ?_ }
  -- Restrict first to the compact open annihilator of a compact open subgroup of B.
  have hbasis := NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup (G := B)
  obtain ⟨N, hN, _⟩ := hbasis.mem_iff.mp Filter.univ_mem
  let S := N.toSubgroup.pontryaginAnnihilator
  have hcompact : CompactSpace S :=
    isCompact_iff_compactSpace.mp (Subgroup.isCompact_pontryaginAnnihilator_of_isOpen N.isOpen)
  let T := (N.toSubgroup.comap f.toMonoidHom).pontryaginAnnihilator
  have hT : IsOpen (T : Set (PontryaginDual A)) :=
    Subgroup.isOpen_pontryaginAnnihilator (hf.isCompact_preimage hN)
  have himage : map f '' (S : Set (PontryaginDual B)) = (T : Set (PontryaginDual A)) :=
    image_pontryaginAnnihilator N
  let r : S →* T := ((map f).toMonoidHom.comp S.subtype).codRestrict T fun ψ ↦
    have hmem : map f ψ ∈ (T : Set (PontryaginDual A)) :=
      himage ▸ Set.mem_image_of_mem (map f) ψ.property
    hmem
  have hr : Surjective r := by
    intro χ
    have hmem : (χ : PontryaginDual A) ∈ (T : Set (PontryaginDual A)) := χ.property
    rw [← himage] at hmem
    obtain ⟨ψ, hψ, h⟩ := hmem
    exact ⟨⟨ψ, hψ⟩, Subtype.ext h⟩
  have hc : Continuous r := ((map f).continuous.comp continuous_subtypeVal).subtype_mk _
  have ho := (MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (hc.isClosedMap.isQuotientMap hc hr)).isOpenMap
  -- Since the two annihilators are open, the restricted open map sends identity
  -- neighbourhoods in the full dual to identity neighbourhoods.
  refine IsTopologicalGroup.isOpenMap_iff_nhds_one.2 ?_
  intro W hW
  have hpre : (S.subtype ⁻¹' (map f ⁻¹' W)) ∈ 𝓝 (1 : S) :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds hW
  have hn := (hT.isOpenMap_subtypeVal.comp ho).image_mem_nhds hpre
  have h₁ : ((1 : T) : PontryaginDual A) = 1 := T.subtype.map_one
  simp only [Function.comp_apply, _root_.map_one, h₁] at hn
  refine Filter.mem_of_superset hn ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  exact hψ

end OpenRestriction

/-- The dual of a closed subgroup of a weakly locally compact nonarchimedean abelian group
is canonically the quotient of the ambient dual by the annihilator. -/
noncomputable def _root_.Subgroup.pontryaginDualQuotientByAnnihilatorEquiv
    [WeaklyLocallyCompactSpace B] [NonarchimedeanGroup B]
    (N : Subgroup B) (hN : IsClosed (N : Set B)) :
    PontryaginDual B ⧸ N.pontryaginAnnihilator ≃ₜ* PontryaginDual N :=
  let f := map (TauCeti.ContinuousMonoidHom.subgroupSubtype N)
  have h := isOpenQuotientMap_map_of_isClosedEmbedding (f := _)
    (IsClosedEmbedding.subtypeVal hN)
  let i := ContinuousMulEquiv.refl (PontryaginDual B)
  have hi : i.toMulEquiv.toMonoidHom = MonoidHom.id _ := rfl
  let e := i.quotientCongr N.pontryaginAnnihilator f.ker (by
    rw [hi, Subgroup.map_id]
    exact N.pontryaginAnnihilator_eq_ker)
  e.trans (ContinuousMulEquiv.quotientKerEquivOfSurjective f.toMonoidHom
    h.isQuotientMap.isStrictMap h.surjective)

/-- The isomorphism from the quotient dual evaluates a representative by restriction. -/
@[simp]
theorem _root_.Subgroup.pontryaginDualQuotientByAnnihilatorEquiv_apply_mk
    [WeaklyLocallyCompactSpace B] [NonarchimedeanGroup B]
    (N : Subgroup B) (hN : IsClosed (N : Set B)) (χ : PontryaginDual B) (x : N) :
    N.pontryaginDualQuotientByAnnihilatorEquiv hN (χ : PontryaginDual B ⧸ N.pontryaginAnnihilator) x
      = χ x := by
  simp only [Subgroup.pontryaginDualQuotientByAnnihilatorEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.quotientCongr_mk, ContinuousMulEquiv.refl_apply,
    ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk,
    _root_.ContinuousMonoidHom.coe_toMonoidHom]
  exact (map_apply (TauCeti.ContinuousMonoidHom.subgroupSubtype N) χ x).trans
    (congrArg χ (TauCeti.ContinuousMonoidHom.subgroupSubtype_apply N x))

/-- Exactness at the middle term dualizes whenever the second homomorphism is a quotient map. -/
theorem mulExact_map {G H J : Type*} [Group G] [Group H] [Group J]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace J]
    {f : G →ₜ* H} {g : H →ₜ* J} (h : MulExact f g)
    (hg : IsQuotientMap g) : MulExact (map g) (map f) := by
  intro χ
  constructor
  · intro hχ
    let e := ContinuousMulEquiv.quotientKerEquivOfSurjective g.toMonoidHom
      hg.isStrictMap hg.surjective
    have hker : g.ker ≤ χ.ker := by
      intro b hb
      obtain ⟨a, rfl⟩ := (h b).1 (MonoidHom.mem_ker.mp hb)
      exact DFunLike.congr_fun hχ a
    let ψ : PontryaginDual J := (χ.quotientLift g.ker hker).comp e.symm.toContinuousMonoidHom
    refine ⟨ψ, PontryaginDual.ext fun b ↦ ?_⟩
    have hb : e.symm (g b) = (b : H ⧸ g.ker) :=
      ContinuousMulEquiv.quotientKerEquivOfSurjective_symm_apply _ _ _ b
    calc
      map g ψ b = ψ (g b) := map_apply g ψ b
      _ = χ.quotientLift g.ker hker (e.symm (g b)) := rfl
      _ = χ b := (congrArg (χ.quotientLift g.ker hker) hb).trans
        (ContinuousMonoidHom.quotientLift_mk (χ : H →ₜ* Circle) g.ker hker b)
  · rintro ⟨ψ, rfl⟩
    exact PontryaginDual.ext fun a ↦ by
      have ha : g (f a) = 1 := (h (f a)).2 (Set.mem_range_self a)
      simp [ha]

/-- The Pontryagin dual of a strict short exact sequence with a weakly locally compact
nonarchimedean abelian middle term is strict short exact in the reverse direction. -/
theorem isSES_map_of_nonarchimedean [WeaklyLocallyCompactSpace B]
    [NonarchimedeanGroup B] {f : A →ₜ* B} {g : B →ₜ* C}
    (h : TopologicalGroup.IsSES f.toMonoidHom g.toMonoidHom) :
    TopologicalGroup.IsSES (map g).toMonoidHom (map f).toMonoidHom where
  isClosedEmbedding := isClosedEmbedding_map_of_isOpenQuotientMap h.isOpenQuotientMap
  isOpenQuotientMap := isOpenQuotientMap_map_of_isClosedEmbedding h.isClosedEmbedding
  mulExact := mulExact_map h.mulExact h.isOpenQuotientMap.isQuotientMap

end PontryaginDual
