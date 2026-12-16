/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Extension
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
public import TauCeti.Topology.Algebra.PontryaginDual.Functoriality
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.GroupTheory.Divisible.Extension
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Descent
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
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

* `Topology.IsInducing.pontryaginDualMap_surjective` — extension along a homomorphism that induces
  the topology on its domain.
* `Topology.IsClosedEmbedding.isOpenQuotientMap_pontryaginDualMap` — openness of dual restriction.
* `IsOpenQuotientMap.isClosedEmbedding_pontryaginDualMap` — precomposition with an
  open surjection from a weakly locally compact group is a closed embedding.
* `TopologicalGroup.IsSES.pontryaginDualMap` — duals of strict short exact sequences.

## References

* W. Rudin, *Fourier Analysis on Groups*, Interscience (1962), §2.1.
-/

public section

open Function Set Topology TauCeti

open scoped Topology

namespace PontryaginDual

variable {A B C : Type*} [Group A] [CommGroup B] [Group C]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

/-- Continuous characters of a nonarchimedean group have open kernel. -/
theorem isOpen_ker_of_nonarchimedean [NonarchimedeanGroup A]
    (χ : PontryaginDual A) : IsOpen (χ.ker : Set A) := by
  obtain ⟨U, hU, hker⟩ :=
    χ.exists_mem_nhds_one_forall_le_ker_of_hasNoSmallSubgroups Circle.hasNoSmallSubgroups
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
  · have hcoe : (ψ' : B ⧸ N.toSubgroup → Circle) = ψ :=
      _root_.ContinuousMonoidHom.coe_mk ψ continuous_of_discreteTopology
    rw [PontryaginDual.map_apply, PontryaginDual.map_apply, hcoe]
    have ha := DFunLike.congr_fun hψ a
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply] at ha
    exact ha
  · have hqb : q b = 1 := by simpa [q] using hb
    rw [MonoidHom.mem_ker]
    -- The kernel tests the value of the underlying monoid homomorphism.
    change map q ψ' b = 1
    rw [PontryaginDual.map_apply, hqb, _root_.map_one]

omit [SeparatelyContinuousMul B] in
/-- If a homomorphism into a nonarchimedean abelian group induces the topology on its domain,
every continuous character of the domain extends along it. -/
theorem _root_.Topology.IsInducing.pontryaginDualMap_surjective
    [NonarchimedeanGroup B] (hf : IsInducing f) :
    Surjective (map f) := by
  intro χ
  obtain ⟨U, hU, hker⟩ :=
    χ.exists_mem_nhds_one_forall_le_ker_of_hasNoSmallSubgroups Circle.hasNoSmallSubgroups
  rw [hf.nhds_eq_comap, Filter.mem_comap] at hU
  have hf1 : f (1 : A) = 1 := _root_.map_one f
  rw [hf1] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨N, hN⟩ := NonarchimedeanGroup.is_nonarchimedean V hV
  obtain ⟨ψ, hψ, _⟩ := exists_map_eq_of_comap_le_ker (f := f) N χ
    (hker _ fun a ha ↦ hVU (hN ha))
  exact ⟨ψ, hψ⟩

end Extension

/-- The dual of an open surjection from a weakly locally compact group is a closed embedding. -/
theorem _root_.IsOpenQuotientMap.isClosedEmbedding_pontryaginDualMap
    {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [WeaklyLocallyCompactSpace G] {g : G →ₜ* H} (hg : IsOpenQuotientMap g) :
    IsClosedEmbedding (map g) := by
  let e := ContinuousMulEquiv.quotientKerEquivOfSurjective g.toMonoidHom
    (hg.isQuotientMap.isStrictMap) hg.surjective
  let q := g.ker.quotientMkContinuousMonoidHom
  have hg' : e.toContinuousMonoidHom.comp q = g := by
    ext x
    simp [q, e]
  have heq :
      (map g : PontryaginDual H → PontryaginDual G) = map q ∘ e.pontryaginDual := by
    conv_lhs => rw [← hg']
    rw [map_comp, ← e.toContinuousMonoidHom_pontryaginDual,
      ContinuousMonoidHom.coe_comp, ContinuousMulEquiv.coe_toContinuousMonoidHom]
  rw [heq]
  refine (g.ker.isClosedEmbedding_pontryaginDualMap_quotientMk ?_).comp
    e.pontryaginDual.toHomeomorph.isClosedEmbedding
  intro K hK
  have hq : (QuotientGroup.mk : G → G ⧸ g.ker) = e.symm ∘ g := by
    funext x
    rw [Function.comp_apply, ← DFunLike.congr_fun hg' x]
    simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply,
      ContinuousMulEquiv.coe_toContinuousMonoidHom, ContinuousMulEquiv.symm_apply_apply, q,
      Subgroup.quotientMkContinuousMonoidHom_apply]
  have ho : IsOpenMap (QuotientGroup.mk : G → G ⧸ g.ker) :=
    hq ▸ e.symm.toHomeomorph.isOpenMap.comp hg.isOpenMap
  exact ho.exists_isCompact_subset_image hK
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
    exact MonoidHom.mem_ker.mpr ((map_apply f ψ a).trans (MonoidHom.mem_ker.mp (hψ ha)))
  · intro hχ
    obtain ⟨ψ, hψ, hN⟩ := exists_map_eq_of_comap_le_ker N χ hχ
    exact ⟨ψ, hN, hψ⟩

omit [SeparatelyContinuousMul B] in
/-- The dual of a closed embedding into a weakly locally compact nonarchimedean abelian group is
an open quotient map. -/
theorem _root_.Topology.IsClosedEmbedding.isOpenQuotientMap_pontryaginDualMap
    [WeaklyLocallyCompactSpace B] [NonarchimedeanGroup B] (hf : IsClosedEmbedding f) :
    IsOpenQuotientMap (map f) := by
  refine { surjective := hf.isEmbedding.isInducing.pontryaginDualMap_surjective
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
noncomputable def _root_.Subgroup.pontryaginDualQuotientAnnihilatorEquivPontryaginDual
    [WeaklyLocallyCompactSpace B] [NonarchimedeanGroup B]
    (N : Subgroup B) (hN : IsClosed (N : Set B)) :
    PontryaginDual B ⧸ N.pontryaginAnnihilator ≃ₜ* PontryaginDual N :=
  let f := map (TauCeti.ContinuousMonoidHom.subgroupSubtype N)
  have h := (IsClosedEmbedding.subtypeVal hN).isOpenQuotientMap_pontryaginDualMap
    (f := TauCeti.ContinuousMonoidHom.subgroupSubtype N)
  let i := ContinuousMulEquiv.refl (PontryaginDual B)
  have hi : i.toMulEquiv.toMonoidHom = MonoidHom.id _ := by
    ext χ
    simp [i]
  let e := i.quotientCongr N.pontryaginAnnihilator f.ker (by
    rw [hi, Subgroup.map_id]
    exact N.pontryaginAnnihilator_eq_ker)
  e.trans (ContinuousMulEquiv.quotientKerEquivOfSurjective f.toMonoidHom
    h.isQuotientMap.isStrictMap h.surjective)

/-- The isomorphism from the quotient dual evaluates a representative by restriction. -/
@[simp]
theorem _root_.Subgroup.pontryaginDualQuotientAnnihilatorEquivPontryaginDual_apply_mk
    [WeaklyLocallyCompactSpace B] [NonarchimedeanGroup B]
    (N : Subgroup B) (hN : IsClosed (N : Set B)) (χ : PontryaginDual B) (x : N) :
    N.pontryaginDualQuotientAnnihilatorEquivPontryaginDual hN
      (χ : PontryaginDual B ⧸ N.pontryaginAnnihilator) x = χ x := by
  simp [Subgroup.pontryaginDualQuotientAnnihilatorEquivPontryaginDual,
    ContinuousMulEquiv.quotientCongr_mk, TauCeti.ContinuousMonoidHom.subgroupSubtype_apply]

/-- The inverse restriction isomorphism returns the coset of any character extending the
given subgroup character. -/
theorem _root_.Subgroup.pontryaginDualQuotientAnnihilatorEquivPontryaginDual_symm_apply_eq_mk_iff
    [WeaklyLocallyCompactSpace B] [NonarchimedeanGroup B]
    (N : Subgroup B) (hN : IsClosed (N : Set B)) (ψ : PontryaginDual N) (χ : PontryaginDual B) :
    (N.pontryaginDualQuotientAnnihilatorEquivPontryaginDual hN).symm ψ =
        (χ : PontryaginDual B ⧸ N.pontryaginAnnihilator) ↔ ∀ x : N, χ x = ψ x := by
  rw [ContinuousMulEquiv.symm_apply_eq]
  exact ⟨fun h x ↦ by simpa using (DFunLike.congr_fun h x).symm,
    fun h ↦ PontryaginDual.ext fun x ↦ by simpa using (h x).symm⟩

/-- Exactness at the middle term dualizes whenever the second homomorphism is a quotient map. -/
theorem _root_.Function.MulExact.pontryaginDualMap {G H J : Type*} [Group G] [Group H] [Group J]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace J]
    {f : G →ₜ* H} {g : H →ₜ* J} (h : MulExact f g)
    (hg : IsQuotientMap g) : MulExact (map g) (map f) := by
  intro χ
  constructor
  · intro hχ
    have hker : g.ker ≤ χ.ker := by
      intro b hb
      obtain ⟨a, rfl⟩ := (h b).1 (MonoidHom.mem_ker.mp hb)
      apply MonoidHom.mem_ker.mpr
      exact (map_apply f χ a).symm.trans (by rw [hχ, one_apply])
    let ψ := _root_.ContinuousMonoidHom.liftOfIsQuotientMap g hg χ hker
    exact ⟨ψ, PontryaginDual.ext fun b ↦
      (map_apply g ψ b).trans
        (_root_.ContinuousMonoidHom.liftOfIsQuotientMap_comp_apply g hg χ hker b)⟩
  · rintro ⟨ψ, rfl⟩
    exact PontryaginDual.ext fun a ↦ by
      have ha : g (f a) = 1 := (h (f a)).2 (Set.mem_range_self a)
      simp [ha]

/-- The Pontryagin dual of a strict short exact sequence with a weakly locally compact
nonarchimedean abelian middle term is strict short exact in the reverse direction. -/
theorem _root_.TopologicalGroup.IsSES.pontryaginDualMap [WeaklyLocallyCompactSpace B]
    [NonarchimedeanGroup B] {f : A →ₜ* B} {g : B →ₜ* C}
    (h : TopologicalGroup.IsSES f.toMonoidHom g.toMonoidHom) :
    TopologicalGroup.IsSES (map g).toMonoidHom (map f).toMonoidHom where
  isClosedEmbedding := h.isOpenQuotientMap.isClosedEmbedding_pontryaginDualMap
  isOpenQuotientMap := h.isClosedEmbedding.isOpenQuotientMap_pontryaginDualMap
  mulExact := h.mulExact.pontryaginDualMap h.isOpenQuotientMap.isQuotientMap

end PontryaginDual
