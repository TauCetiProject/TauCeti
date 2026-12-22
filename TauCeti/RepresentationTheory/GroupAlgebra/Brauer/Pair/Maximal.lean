/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Pair.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.DefectGroup.Basic
import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.NormalPSubgroup
import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Trace
import TauCeti.RepresentationTheory.GroupAlgebra.DefectGroup.NormalPSubgroup

/-!
# Maximal Brauer pairs and defect groups

Let `G` be a finite group, `k` a field of characteristic `p` and `B` a block of `k[G]`. The
`B`-Brauer pairs are the Brauer pairs `(Q, f)` with `(1, e_B) ≤ (Q, f)`. This file proves the
analogue of Sylow's theorem for them:

* the first component of a maximal `B`-Brauer pair is a defect group of `B`, and every defect group
  of `B` occurs (`TauCeti.BrauerPair.maximal_iff_isDefectGroup`,
  `TauCeti.BrauerPair.exists_maximal_subgroup_eq_iff`);
* any two maximal `B`-Brauer pairs are conjugate in `G`
  (`TauCeti.BrauerPair.exists_eq_smul_of_maximal`).

Both rest on one construction. Let `(Q, f)` be a maximal Brauer pair with stabilizer `I` in `G`.
Then `f`, read in `k[I]`, is a block idempotent, and a defect group `D ≥ Q` of it carries a Brauer
pair containing `(Q, f)`, so `D = Q` and `f = Tr_Q^I(a)`. The element `w = Tr_Q^G(a)` of `Z(k[G])`
then satisfies `Br_Q(w) = ∑ gfg⁻¹`, summed over the conjugates of `f` under `N_G(Q)`. If `(Q, f)`
is a `B`-Brauer pair, then `w e_B` is not nilpotent, so it is invertible in the local ring
`Z(k[G]) e_B`. Hence `e_B` is a trace from `Q`, which makes `Q` a defect group, and `Br_Q(e_B)` is
a multiple of `Br_Q(w)`, so that every block `f'` of `k[C_G(Q)]` with `Br_Q(e_B) f' ≠ 0` is a
conjugate of `f`.

## References

* D. A. Craven, *Fusion systems*, lecture notes, 2008, Definition 2.10 and Theorems 2.11 and 2.12,
  pp. 24–25.
-/

public section

namespace TauCeti

namespace BrauerPair

open MonoidAlgebra
open scoped Pointwise

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

section Stabilizer

variable {R G : Type*} [CommSemiring R] [Group G] {p : ℕ}

/-- The stabilizer of a Brauer pair `(Q, f)` normalizes `Q`. -/
theorem stabilizer_le_normalizer (P : BrauerPair R G p) :
    MulAction.stabilizer G P ≤ Subgroup.normalizer (P.subgroup : Set G) := fun _ hg =>
  subgroup_smul_eq_iff.1 (congrArg subgroup (MulAction.mem_stabilizer_iff.1 hg))

/-- An element of `N_G(Q)` stabilizes the Brauer pair `(Q, f)` exactly when it fixes `f`. -/
theorem mem_stabilizer_iff {P : BrauerPair R G p} {g : G} :
    g ∈ MulAction.stabilizer G P ↔ g ∈ Subgroup.normalizer (P.subgroup : Set G) ∧
      conjRepresentation R G g P.idempotent = P.idempotent :=
  ⟨fun hg => ⟨P.stabilizer_le_normalizer hg, by
      rw [← idempotent_smul, MulAction.mem_stabilizer_iff.1 hg]⟩,
    fun ⟨hg, h⟩ => BrauerPair.ext (subgroup_smul_eq_iff.2 hg)
      ((idempotent_smul g P).trans h)⟩

/-- The first component of a Brauer pair stabilizes it. -/
theorem subgroup_le_stabilizer (P : BrauerPair R G p) :
    P.subgroup ≤ MulAction.stabilizer G P := fun g hg =>
  mem_stabilizer_iff.2 ⟨Subgroup.le_normalizer hg,
    mem_conjInvariants_iff.1 P.idempotent_mem_conjInvariants g hg⟩

/-- The centralizer of the first component of a Brauer pair stabilizes the pair. -/
theorem centralizer_le_stabilizer (P : BrauerPair R G p) :
    Subgroup.centralizer (P.subgroup : Set G) ≤ MulAction.stabilizer G P := fun g hg =>
  mem_stabilizer_iff.2 ⟨Subgroup.centralizer_le_normalizer _ hg,
    mem_conjInvariants_iff.1 P.idempotent_mem_conjInvariants_centralizer g hg⟩

/-- The block of a Brauer pair is fixed by conjugation by the stabilizer of the pair. -/
theorem idempotent_mem_conjInvariants_stabilizer (P : BrauerPair R G p) :
    P.idempotent ∈ conjInvariants R (MulAction.stabilizer G P) :=
  mem_conjInvariants_iff.2 fun _ hg => (mem_stabilizer_iff.1 hg).2

private theorem mapDomainRingHom_subtype_inclusion (P : BrauerPair R G p)
    (x : MonoidAlgebra R (Subgroup.centralizer (P.subgroup : Set G))) :
    mapDomainRingHom R (MulAction.stabilizer G P).subtype
        (mapDomainRingHom R (Subgroup.inclusion P.centralizer_le_stabilizer) x) =
      mapDomainRingHom R (Subgroup.centralizer (P.subgroup : Set G)).subtype x := by
  rw [← RingHom.comp_apply, ← mapDomainRingHom_comp, Subgroup.subtype_comp_inclusion]

/-- The block `f` of a Brauer pair `(Q, f)`, read in the group algebra of the stabilizer `I` of the
pair, where it is central. -/
private noncomputable def stabilizerBlock (P : BrauerPair R G p) :
    Subalgebra.center R (MonoidAlgebra R (MulAction.stabilizer G P)) :=
  ⟨mapDomainRingHom R (Subgroup.inclusion P.centralizer_le_stabilizer) P.block, by
    rw [← conjInvariants_top, mem_conjInvariants_iff]
    intro g _
    refine mapDomain_injective (Subgroup.subtype_injective (MulAction.stabilizer G P)) ?_
    refine (mapDomainRingHom_conjRepresentation _ g _).trans (.trans ?_
      (P.mapDomainRingHom_subtype_inclusion P.block).symm)
    rw [mapDomainRingHom_subtype_inclusion, ← idempotent_def]
    exact (mem_stabilizer_iff.1 g.property).2⟩

private theorem mapDomainRingHom_stabilizerBlock (P : BrauerPair R G p) :
    mapDomainRingHom R (MulAction.stabilizer G P).subtype P.stabilizerBlock = P.idempotent :=
  (P.mapDomainRingHom_subtype_inclusion P.block).trans P.idempotent_def.symm

end Stabilizer

section Field

variable {k G : Type*} [Field k] [Group G] [Finite G] {p : ℕ} [Fact p.Prime] [CharP k p]
  {P P' : BrauerPair k G p}

/-- An idempotent of `k[I]`, for `I` the stabilizer of `(Q, f)`, vanishes when its Brauer projection
at the normal `p`-subgroup `Q` of `I` does. -/
private theorem eq_zero_of_brauerProjection_eq_zero
    {z : MonoidAlgebra k (MulAction.stabilizer G P)}
    (hz : z ∈ Subalgebra.center k (MonoidAlgebra k (MulAction.stabilizer G P)))
    (hidem : IsIdempotentElem z)
    (h : brauerProjection P.subgroup
      (mapDomainRingHom k (MulAction.stabilizer G P).subtype z) = 0) :
    z = 0 := by
  by_contra hne
  have : (P.subgroup.subgroupOf (MulAction.stabilizer G P)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer P.subgroup_le_stabilizer).2
      P.stabilizer_le_normalizer
  refine brauerProjection_ne_zero_of_isPGroup_of_normal
    (Q := P.subgroup.subgroupOf (MulAction.stabilizer G P))
    (P.isPGroup.comap_of_injective _ (Subgroup.subtype_injective _))
    (center_le_conjInvariants _ hz) hidem hne
    (brauerProjection_eq_zero_of_mapDomainRingHom_subtype ?_)
  rwa [Subgroup.map_subgroupOf_eq_of_le P.subgroup_le_stabilizer]

/-- The block `f` of `(Q, f)` is a block idempotent of the stabilizer `I` of the pair: a central
idempotent of `k[I]` is determined by its Brauer projection at the normal `p`-subgroup `Q`. -/
private theorem isBlockIdempotent_stabilizerBlock (P : BrauerPair k G p) :
    IsBlockIdempotent P.stabilizerBlock := by
  set ι := mapDomainRingHom k (MulAction.stabilizer G P).subtype
  have hF : ι P.stabilizerBlock = P.idempotent := P.mapDomainRingHom_stabilizerBlock
  have hinj : Function.Injective ι :=
    mapDomain_injective (Subgroup.subtype_injective (MulAction.stabilizer G P))
  have hFi : IsIdempotentElem P.stabilizerBlock := Subtype.ext <| hinj <| by
    rw [MulMemClass.coe_mul, map_mul, hF, P.isIdempotentElem_idempotent.eq]
  refine isPrimitiveIdempotent_of_eq_zero_or_eq hFi (fun h => P.idempotent_ne_zero (by
    rw [← hF, h, ZeroMemClass.coe_zero, map_zero])) fun z hz hFz _ => ?_
  have hzi : IsIdempotentElem (ι z) := (hz.map (Subalgebra.center k _).val).map ι
  have hzI : ι z ∈ conjInvariants k (MulAction.stabilizer G P) :=
    mapDomainRingHom_subtype_mem_conjInvariants le_rfl (center_le_conjInvariants _ z.property)
  have hzQ := conjInvariants_anti P.subgroup_le_stabilizer hzI
  have hFz' : brauerProjection P.subgroup (ι z) * P.block = brauerProjection P.subgroup (ι z) := by
    rw [← brauerProjection_idempotent, ← brauerProjection_mul P.isPGroup hzQ
      P.idempotent_mem_conjInvariants, ← hF, ← map_mul, ← MulMemClass.coe_mul, mul_comm, hFz]
  have hBr : IsIdempotentElem (brauerProjection P.subgroup (ι z)) := by
    rw [IsIdempotentElem, ← brauerProjection_mul P.isPGroup hzQ hzQ, hzi.eq]
  refine (P.mul_block_eq_zero_or_eq hBr (brauerProjection_mem_center
    (conjInvariants_anti P.centralizer_le_stabilizer hzI))).imp (fun h => ?_) fun h => ?_
  · exact Subtype.ext (eq_zero_of_brauerProjection_eq_zero z.property
      (hz.map (Subalgebra.center k _).val) (hFz'.symm.trans h))
  · refine (sub_eq_zero.1 (Subtype.ext (eq_zero_of_brauerProjection_eq_zero
      (P.stabilizerBlock - z).property ((hz.sub hFi (by rw [mul_comm, hFz]) hFz).map
        (Subalgebra.center k _).val) ?_))).symm
    rw [AddSubgroupClass.coe_sub, map_sub, map_sub, hF, brauerProjection_idempotent, ← hFz', h,
      sub_self]

/-- For a maximal Brauer pair `(Q, f)` with stabilizer `I`, `f = Tr_Q^I(a)` for some
`a ∈ k[G]^Q`. -/
private theorem exists_relTrace_eq_idempotent (hP : IsMax P) :
    ∃ a : conjInvariants k P.subgroup,
      (relTrace k P.subgroup (MulAction.stabilizer G P) a : MonoidAlgebra k G) = P.idempotent := by
  set I := MulAction.stabilizer G P
  have hb := P.isBlockIdempotent_stabilizerBlock
  obtain ⟨D, hD⟩ := hb.exists_isDefectGroup p
  have hQD : P.subgroup.subgroupOf I ≤ D := hb.subgroupOf_le_of_isDefectGroup P.isPGroup
    P.subgroup_le_stabilizer P.stabilizer_le_normalizer hD
  have hDI : D.map I.subtype ≤ I := Subgroup.map_subtype_le D
  have hQD' : P.subgroup ≤ D.map I.subtype := by
    rw [← Subgroup.map_subgroupOf_eq_of_le P.subgroup_le_stabilizer]
    exact Subgroup.map_mono hQD
  have hne : brauerProjection (D.map I.subtype) P.idempotent ≠ 0 := fun h =>
    hD.brauerProjection_ne_zero (brauerProjection_eq_zero_of_mapDomainRingHom_subtype
      (by rwa [mapDomainRingHom_stabilizerBlock]))
  -- A Brauer pair over the defect group `D` contains `(Q, f)`, so `D = Q` by maximality.
  obtain ⟨P₁, hP₁, hne₁⟩ := exists_brauerProjection_mul_block_ne_zero (hD.isPGroup.map _) hne
  have hinv : P.idempotent ∈ conjInvariants k P₁.subgroup :=
    conjInvariants_anti (hP₁.trans_le hDI) P.idempotent_mem_conjInvariants_stabilizer
  have hle : P.NormalLE P₁ :=
    { subgroup_le := hP₁ ▸ hQD'
      le_normalizer := hP₁ ▸ hDI.trans P.stabilizer_le_normalizer
      mem_conjInvariants := hinv
      brauerProjection_mul_block := (P₁.mul_block_eq_zero_or_eq
        (by rw [IsIdempotentElem, ← brauerProjection_mul P₁.isPGroup hinv hinv,
          P.isIdempotentElem_idempotent.eq])
        (brauerProjection_mem_center (conjInvariants_anti (Subgroup.centralizer_le
          (SetLike.coe_subset_coe.2 (hP₁ ▸ hQD')))
          P.idempotent_mem_conjInvariants_centralizer))).resolve_left hne₁ }
  have hDQ : D = P.subgroup.subgroupOf I := by
    have hDD : (D.map I.subtype).subgroupOf I = D :=
      Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _) D
    rw [← hDD, ← hP₁, hP.eq_of_ge hle.le]
  subst hDQ
  obtain ⟨a, ha⟩ := (hb.isDefectGroup_iff_minimal.1 hD).prop
  refine ⟨⟨_, mapDomainRingHom_subtype_mem_conjInvariants P.subgroup_le_stabilizer a.property⟩, ?_⟩
  rw [← mapDomainRingHom_subtype_relTrace_top P.subgroup_le_stabilizer, ha,
    mapDomainRingHom_stabilizerBlock]

/-- For a maximal Brauer pair `(Q, f)` there is an element `w` of `Tr_Q^G(k[G]^Q)` with
`Br_Q(w) = ∑ gfg⁻¹`, summed over the conjugates of `f` under `N_G(Q)`. -/
private theorem exists_mem_relTraceIdeal (hP : IsMax P) :
    ∃ w ∈ relTraceIdeal k (le_top : P.subgroup ≤ ⊤),
      brauerProjection P.subgroup (w : MonoidAlgebra k G) * P.block = P.block ∧
      ∀ P' : BrauerPair k G p, P'.subgroup = P.subgroup → (∀ g : G, P' ≠ g • P) →
        brauerProjection P'.subgroup (w : MonoidAlgebra k G) * P'.block = 0 := by
  set I := MulAction.stabilizer G P
  set N := Subgroup.normalizer (P.subgroup : Set G)
  obtain ⟨a, ha⟩ := exists_relTrace_eq_idempotent hP
  have hw : brauerProjection P.subgroup (relTrace k P.subgroup ⊤ a : MonoidAlgebra k G) =
      ∑ q : N ⧸ I.subgroupOf N, brauerProjection P.subgroup ((q.out : G) • P).idempotent := by
    rw [brauerProjection_relTrace_top_eq_normalizer P.isPGroup,
      ← relTrace_relTrace P.subgroup_le_stabilizer P.stabilizer_le_normalizer, coe_relTrace,
      map_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [idempotent_smul, ha]
  have hq (q : N ⧸ I.subgroupOf N) : ((q.out : G) • P).subgroup = P.subgroup :=
    subgroup_smul_eq_iff.2 q.out.property
  refine ⟨_, relTrace_mem_relTraceIdeal le_top a, ?_, fun P' hP' hne => ?_⟩
  · rw [hw, Finset.sum_mul, Finset.sum_eq_single ((1 : N) : N ⧸ I.subgroupOf N)]
    · have h1 : ((((1 : N) : N ⧸ I.subgroupOf N).out : N) : G) • P = P := by
        have := QuotientGroup.eq.1 (Quotient.out_eq' ((1 : N) : N ⧸ I.subgroupOf N))
        rw [mul_one, inv_mem_iff, Subgroup.mem_subgroupOf] at this
        exact MulAction.mem_stabilizer_iff.1 this
      rw [h1, brauerProjection_idempotent, P.isBlockIdempotent.isIdempotentElem_val.eq]
    · refine fun q _ hq1 => brauerProjection_idempotent_mul_block_eq_zero (hq q) fun h => hq1 ?_
      rw [← Quotient.out_eq' q]
      refine QuotientGroup.eq.2 ?_
      rw [mul_one, inv_mem_iff, Subgroup.mem_subgroupOf]
      exact MulAction.mem_stabilizer_iff.2 h
    · exact fun h => (h (Finset.mem_univ _)).elim
  · obtain ⟨Q', hQ', f', hf'⟩ := P'
    obtain rfl : Q' = P.subgroup := hP'
    rw [hw, Finset.sum_mul]
    exact Finset.sum_eq_zero fun q _ =>
      brauerProjection_idempotent_mul_block_eq_zero (P' := ⟨_, hQ', f', hf'⟩) (hq q)
        (hne q.out).symm

variable {b : Subalgebra.center k (MonoidAlgebra k G)}

/-- If `(Q, f)` is a `B`-Brauer pair and `w ∈ Z(k[G])` satisfies `Br_Q(w) f = f`, then `w e_B` is
invertible in the local ring `Z(k[G]) e_B`. -/
private theorem exists_mul_mul_eq (hb : IsBlockIdempotent b) (hbP : ofBlock p hb ≤ P)
    {w : conjInvariants k (⊤ : Subgroup G)}
    (hw : brauerProjection P.subgroup (w : MonoidAlgebra k G) * P.block = P.block) :
    ∃ z : conjInvariants k (⊤ : Subgroup G),
      ((w * z : conjInvariants k (⊤ : Subgroup G)) : MonoidAlgebra k G) * b = b := by
  have : IsArtinianRing (conjInvariants k (⊤ : Subgroup G)) := IsArtinianRing.of_finite k _
  have hinv (x : conjInvariants k (⊤ : Subgroup G)) : (x : MonoidAlgebra k G) ∈
      conjInvariants k P.subgroup := conjInvariants_anti le_top x.property
  obtain ⟨z, hz⟩ | ⟨z, hz⟩ :=
    hb.isPrimitiveIdempotent_conjInvariants.exists_mul_mul_eq_or w
  · exact ⟨z, congrArg Subtype.val hz⟩
  · refine absurd ?_ ((ofBlock_le_iff_ne_zero hb).1 hbP)
    set e : conjInvariants k (⊤ : Subgroup G) := ⟨b, center_le_conjInvariants ⊤ b.property⟩
    have he : e = z * e * (1 - w) := by rw [mul_comm, ← mul_assoc, hz]
    have h1 : brauerProjection P.subgroup ((1 - w : conjInvariants k (⊤ : Subgroup G)) :
        MonoidAlgebra k G) * P.block = 0 := by
      rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one, map_sub, brauerProjection_one, sub_mul,
        one_mul, hw, sub_self]
    change brauerProjection P.subgroup (e : MonoidAlgebra k G) * P.block = 0
    rw [he, MulMemClass.coe_mul, brauerProjection_mul P.isPGroup (hinv _) (hinv _), mul_assoc, h1,
      mul_zero]

/-- **Maximal Brauer pairs and defect groups** (Craven, Theorems 2.11 and 2.12): a
`B`-Brauer pair `(Q, f)` is maximal exactly when `Q` is a defect group of `B`. -/
theorem maximal_iff_isDefectGroup (hb : IsBlockIdempotent b) (hbP : ofBlock p hb ≤ P) :
    Maximal (ofBlock p hb ≤ ·) P ↔
      IsDefectGroup k p (b : MonoidAlgebra k G) P.subgroup := by
  have hne := ((exists_ofBlock_le_iff hb).1 ⟨P, rfl, hbP⟩).2
  refine ⟨fun h => ?_, fun h => ⟨hbP, fun P' hbP' hle => (eq_of_le_of_subgroup_le hle ?_).ge⟩⟩
  · obtain ⟨w, hwm, hw, -⟩ := exists_mem_relTraceIdeal (maximal_ofBlock_le_iff.1 h).2
    obtain ⟨z, hz⟩ := exists_mul_mul_eq hb hbP hw
    have hmem : (⟨b, center_le_conjInvariants ⊤ b.property⟩ : conjInvariants k (⊤ : Subgroup G)) ∈
        relTraceIdeal k (le_top : P.subgroup ≤ ⊤) := by
      rw [show (⟨b, center_le_conjInvariants ⊤ b.property⟩ : conjInvariants k (⊤ : Subgroup G)) =
        w * z * ⟨b, center_le_conjInvariants ⊤ b.property⟩ from Subtype.ext hz.symm]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hwm)
    exact isDefectGroup_iff.2 ⟨P.isPGroup, hne, fun Q hQ hQb hPQ =>
      eq_of_le_of_mem_relTraceIdeal hmem hQ hQb hPQ⟩
  · obtain ⟨hp', hne'⟩ := (exists_ofBlock_le_iff hb).1 ⟨P', rfl, hbP'⟩
    exact ((isDefectGroup_iff.1 h).2.2 _ hp' hne' (subgroup_mono hle)).le

/-- The first components of the maximal `B`-Brauer pairs are exactly the defect groups of `B`
(Craven, Theorems 2.11 and 2.12). -/
theorem exists_maximal_subgroup_eq_iff (hb : IsBlockIdempotent b) {D : Subgroup G} :
    (∃ P : BrauerPair k G p, Maximal (ofBlock p hb ≤ ·) P ∧
      P.subgroup = D) ↔ IsDefectGroup k p (b : MonoidAlgebra k G) D := by
  refine ⟨?_, fun hD => ?_⟩
  · rintro ⟨P, hP, rfl⟩
    exact (maximal_iff_isDefectGroup hb hP.prop).1 hP
  · obtain ⟨P, rfl, hbP⟩ :=
      (exists_ofBlock_le_iff hb).2 ⟨hD.isPGroup, hD.brauerProjection_ne_zero⟩
    exact ⟨P, (maximal_iff_isDefectGroup hb hbP).2 hD, rfl⟩

/-- **The maximal `B`-Brauer pairs are conjugate in `G`** (Craven, Theorems 2.11 and 2.12). -/
theorem exists_eq_smul_of_maximal {hb : IsBlockIdempotent b}
    (hP : Maximal (ofBlock p hb ≤ ·) P)
    (hP' : Maximal (ofBlock p hb ≤ ·) P') : ∃ g : G, P' = g • P := by
  obtain ⟨g, hg⟩ := hb.isDefectGroup_conj ((maximal_iff_isDefectGroup hb hP.prop).1 hP)
    ((maximal_iff_isDefectGroup hb hP'.prop).1 hP')
  by_contra! hne
  -- After conjugation the two pairs have the same first component `Q`.
  have hbP₁ : ofBlock p hb ≤ g • P := ofBlock_le_smul_iff.2 hP.prop
  have hD₁ : IsDefectGroup k p (b : MonoidAlgebra k G) (g • P).subgroup := by
    rw [subgroup_smul, ← hg]
    exact (maximal_iff_isDefectGroup hb hP'.prop).1 hP'
  obtain ⟨w, -, hw, hw'⟩ := exists_mem_relTraceIdeal
    (maximal_ofBlock_le_iff.1 ((maximal_iff_isDefectGroup hb hbP₁).2 hD₁)).2
  obtain ⟨z, hz⟩ := exists_mul_mul_eq hb hbP₁ hw
  have h0 := hw' P' (hg.trans (subgroup_smul g P).symm) fun h => by rw [smul_smul]; exact hne _
  refine (ofBlock_le_iff_ne_zero hb).1 hP'.prop ?_
  have hinv (x : conjInvariants k (⊤ : Subgroup G)) : (x : MonoidAlgebra k G) ∈
      conjInvariants k P'.subgroup := conjInvariants_anti le_top x.property
  rw [← hz, Subalgebra.mem_center_iff.1 b.property, mul_comm w z, MulMemClass.coe_mul,
    ← mul_assoc, brauerProjection_mul P'.isPGroup
      (mul_mem (center_le_conjInvariants _ b.property) (hinv z)) (hinv w), mul_assoc, h0, mul_zero]

end Field

end BrauerPair

end TauCeti
