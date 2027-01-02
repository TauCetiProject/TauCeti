/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
import Mathlib.Data.ZMod.QuotientGroup
import TauCeti.Algebra.Group.Subgroup.Prod
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Extension
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Maximal compact subgroups

A *maximal compact subgroup* of a group with a topology is a maximal element among the subgroups
whose underlying set is compact. This file studies them under conjugation and under preimages, and
determines the maximal compact subgroups of a product: they are the products of maximal compact
subgroups of the factors, for binary products and for products over any index type.

If a topological group has a compact open subgroup, for instance if it is locally profinite, then
every compact subgroup is contained in a compact open one
(`Subgroup.exists_compactOpenSubgroup_ge`). So its maximal compact subgroups are open.

Maximal compact subgroups need not exist, for example in the additive group of `ℚ_p`, which is the
union of its compact subgroups `p⁻ⁿ ℤ_p` and is not compact.

## Main results

* `Subgroup.mem_of_maximal_isCompact_of_isOfFinOrder`: a maximal compact subgroup contains every
  finite-order element of its normalizer.
* `Subgroup.maximal_isCompact_iff_exists_eq_conj_smul`: if every compact subgroup is conjugate
  into a maximal compact subgroup `U`, the maximal compact subgroups are the conjugates of `U`.
* `Subgroup.maximal_isCompact_comap`: the compact preimage of a maximal compact subgroup under a
  continuous surjective homomorphism is a maximal compact subgroup;
  `Subgroup.maximal_isCompact_comap_of_isEmbedding`: likewise for a surjective topological
  embedding, where compactness of the preimage is automatic.
* `Subgroup.maximal_isCompact_comap_iff`: maximal compact subgroups correspond under isomorphisms
  of topological groups.
* `Subgroup.maximal_isCompact_pi`: a product of maximal compact subgroups is a maximal compact
  subgroup of the product group.
* `Subgroup.maximal_isCompact_prod_iff`, `Subgroup.maximal_isCompact_pi_iff`: a product of
  subgroups is maximal compact exactly when every factor is.
* `Subgroup.maximal_isCompact_iff_exists_eq_prod`, `Subgroup.maximal_isCompact_iff_exists_eq_pi`:
  every maximal compact subgroup of a product is a product of maximal compact subgroups.
* `Subgroup.isOpen_of_maximal_isCompact`: maximal compact subgroups are open, if there is any
  compact open subgroup.
-/

public section

namespace Subgroup

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- A compact subgroup normalizing a maximal compact subgroup lies in it. -/
@[to_additive /-- A compact additive subgroup normalizing a maximal compact additive subgroup
lies in it. -/]
theorem le_of_maximal_isCompact_of_le_normalizer [ContinuousMul G] {C K : Subgroup G}
    (hK : Maximal (fun U : Subgroup G ↦ IsCompact (U : Set G)) K) (hC : IsCompact (C : Set G))
    (hCK : C ≤ normalizer (K : Set G)) : C ≤ K :=
  le_sup_left.trans (hK.2 (isCompact_sup_of_le_normalizer hC hK.1 hCK) le_sup_right)

/-- An element of finite order normalizing a maximal compact subgroup belongs to it. -/
@[to_additive /-- An element of finite additive order normalizing a maximal compact additive
subgroup belongs to it. -/]
theorem mem_of_maximal_isCompact_of_isOfFinOrder [ContinuousMul G] {K : Subgroup G}
    (hK : Maximal (fun U : Subgroup G ↦ IsCompact (U : Set G)) K)
    {x : G} (hx : IsOfFinOrder x) (hxK : x ∈ normalizer (K : Set G)) : x ∈ K := by
  have := hx.finite_zpowers
  exact zpowers_le.mp (le_of_maximal_isCompact_of_le_normalizer hK
    (Set.toFinite (zpowers x : Set G)).isCompact (zpowers_le.mpr hxK))

open scoped Pointwise in
/-- **The maximal compact subgroups are the conjugates of one of them.** If `U` is a maximal
compact subgroup of a group with continuous multiplication and every compact subgroup is conjugate
into `U`, then the maximal compact subgroups are exactly the conjugates of `U`. -/
theorem maximal_isCompact_iff_exists_eq_conj_smul [ContinuousMul G] {U : Subgroup G}
    (hU : Maximal (fun H : Subgroup G ↦ IsCompact (H : Set G)) U)
    (hconj : ∀ K : Subgroup G, IsCompact (K : Set G) → ∃ g : G, MulAut.conj g • K ≤ U)
    {K : Subgroup G} :
    Maximal (fun H : Subgroup G ↦ IsCompact (H : Set G)) K ↔ ∃ g : G, K = MulAut.conj g • U := by
  constructor
  · intro hK
    obtain ⟨g, hg⟩ := hconj K hK.1
    have hle : K ≤ MulAut.conj g⁻¹ • U := by
      rwa [map_inv, ← pointwise_smul_subset_iff]
    exact ⟨g⁻¹, le_antisymm hle (hK.2 (isCompact_conj_smul _ hU.1) hle)⟩
  · rintro ⟨g, rfl⟩
    refine ⟨isCompact_conj_smul g hU.1, fun L hL hle ↦ ?_⟩
    rw [pointwise_smul_subset_iff, ← map_inv] at hle
    rw [hU.eq_of_le (isCompact_conj_smul _ hL) hle, map_inv, smul_inv_smul]

/-- If `K` is a maximal compact subgroup of `H` and `f : G →* H` is a continuous surjective
homomorphism with `f⁻¹(K)` compact, then `f⁻¹(K)` is a maximal compact subgroup of `G`. -/
theorem maximal_isCompact_comap {f : G →* H} (hf : Continuous f)
    (hsurj : Function.Surjective f) {K : Subgroup H}
    (hK : Maximal (fun L : Subgroup H ↦ IsCompact (L : Set H)) K)
    (hKc : IsCompact (K.comap f : Set G)) :
    Maximal (fun L : Subgroup G ↦ IsCompact (L : Set G)) (K.comap f) := by
  refine ⟨hKc, fun L hL hle ↦ map_le_iff_le_comap.1 (hK.2 (isCompact_map hL f hf) fun k hk ↦ ?_)⟩
  obtain ⟨g, rfl⟩ := hsurj k
  exact ⟨g, hle hk, rfl⟩

/-- If `K` is a maximal compact subgroup of `H` and `f : G →* H` is a surjective homomorphism
which is a topological embedding, then `f⁻¹(K)` is a maximal compact subgroup of `G`. Unlike
`Subgroup.maximal_isCompact_comap`, compactness of `f⁻¹(K)` is automatic here. -/
theorem maximal_isCompact_comap_of_isEmbedding {f : G →* H} (hf : Topology.IsEmbedding f)
    (hsurj : Function.Surjective f) {K : Subgroup H}
    (hK : Maximal (fun L : Subgroup H ↦ IsCompact (L : Set H)) K) :
    Maximal (fun L : Subgroup G ↦ IsCompact (L : Set G)) (K.comap f) := by
  refine maximal_isCompact_comap hf.continuous hsurj hK ?_
  rw [hf.isCompact_iff, coe_comap, Set.image_preimage_eq _ hsurj]
  exact hK.1

/-- Under an isomorphism of topological groups, a subgroup is maximal compact exactly when its
preimage is. -/
theorem maximal_isCompact_comap_iff (e : G ≃ₜ* H) {K : Subgroup H} :
    Maximal (fun L : Subgroup G ↦ IsCompact (L : Set G)) (K.comap (e : G →* H)) ↔
      Maximal (fun L : Subgroup H ↦ IsCompact (L : Set H)) K := by
  refine ⟨fun h ↦ ?_, maximal_isCompact_comap_of_isEmbedding e.toHomeomorph.isEmbedding
    e.surjective⟩
  have h' := maximal_isCompact_comap_of_isEmbedding (f := (e.symm : H →* G))
    e.symm.toHomeomorph.isEmbedding e.symm.surjective h
  have he : (K.comap (e : G →* H)).comap (e.symm : H →* G) = K := by
    ext x
    simp
  rwa [he] at h'

section Prod

/-- **A product of two subgroups is maximal compact exactly when both factors are.** -/
theorem maximal_isCompact_prod_iff {K : Subgroup G} {L : Subgroup H} :
    Maximal (fun U : Subgroup (G × H) ↦ IsCompact (U : Set (G × H))) (K.prod L) ↔
      Maximal (fun U : Subgroup G ↦ IsCompact (U : Set G)) K ∧
        Maximal (fun U : Subgroup H ↦ IsCompact (U : Set H)) L := by
  constructor
  · intro h
    have hK : IsCompact (K : Set G) := by
      simpa only [prod_map_fst] using isCompact_map h.1 (MonoidHom.fst G H) continuous_fst
    have hL : IsCompact (L : Set H) := by
      simpa only [prod_map_snd] using isCompact_map h.1 (MonoidHom.snd G H) continuous_snd
    refine ⟨⟨hK, fun U hU hle g hg ↦ ?_⟩, ⟨hL, fun U hU hle g hg ↦ ?_⟩⟩
    · exact (mem_prod.1 (h.2 (y := U.prod L) (by simpa only [coe_prod] using hU.prod hL)
        (prod_mono_left L hle) (mem_prod.2 ⟨hg, L.one_mem⟩ : (g, 1) ∈ U.prod L))).1
    · exact (mem_prod.1 (h.2 (y := K.prod U) (by simpa only [coe_prod] using hK.prod hU)
        (prod_mono_right K hle) (mem_prod.2 ⟨K.one_mem, hg⟩ : (1, g) ∈ K.prod U))).2
  · rintro ⟨hK, hL⟩
    refine ⟨by simpa only [coe_prod] using hK.1.prod hL.1, fun U hU hle x hx ↦ mem_prod.2 ⟨?_, ?_⟩⟩
    · exact hK.2 (isCompact_map hU (MonoidHom.fst G H) continuous_fst)
        (fun g hg ↦ ⟨(g, 1), hle (mem_prod.2 ⟨hg, L.one_mem⟩), rfl⟩) ⟨x, hx, rfl⟩
    · exact hL.2 (isCompact_map hU (MonoidHom.snd G H) continuous_snd)
        (fun g hg ↦ ⟨(1, g), hle (mem_prod.2 ⟨K.one_mem, hg⟩), rfl⟩) ⟨x, hx, rfl⟩

/-- **The maximal compact subgroups of `G × H` are the products of maximal compact subgroups** of
`G` and `H`. -/
theorem maximal_isCompact_iff_exists_eq_prod {U : Subgroup (G × H)} :
    Maximal (fun U : Subgroup (G × H) ↦ IsCompact (U : Set (G × H))) U ↔
      ∃ (K : Subgroup G) (L : Subgroup H),
        Maximal (fun K : Subgroup G ↦ IsCompact (K : Set G)) K ∧
          Maximal (fun L : Subgroup H ↦ IsCompact (L : Set H)) L ∧ U = K.prod L := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hU : U = (U.map (MonoidHom.fst G H)).prod (U.map (MonoidHom.snd G H)) := by
      refine h.eq_of_le ?_ fun x hx ↦ mem_prod.2 ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩
      simpa only [coe_prod] using (isCompact_map h.1 _ continuous_fst).prod
        (isCompact_map h.1 _ continuous_snd)
    have h' := maximal_isCompact_prod_iff.1 (hU ▸ h)
    exact ⟨_, _, h'.1, h'.2, hU⟩
  · rintro ⟨K, L, hK, hL, rfl⟩
    exact maximal_isCompact_prod_iff.2 ⟨hK, hL⟩

end Prod

section Pi

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]

/-- **A product of maximal compact subgroups is maximal compact**: if `K i` is a maximal compact
subgroup of `G i` for every `i`, then `∏ i, K i` is a maximal compact subgroup of `∏ i, G i`. The
index type may be infinite. -/
theorem maximal_isCompact_pi {K : ∀ i, Subgroup (G i)}
    (hK : ∀ i, Maximal (fun L : Subgroup (G i) ↦ IsCompact (L : Set (G i))) (K i)) :
    Maximal (fun L : Subgroup (∀ i, G i) ↦ IsCompact (L : Set (∀ i, G i))) (pi Set.univ K) := by
  classical
  refine ⟨?_, fun L hL hle g hg ↦ (mem_pi _).2 fun i _ ↦ ?_⟩
  · simpa only [coe_pi] using isCompact_univ_pi fun i ↦ (hK i).1
  · -- The image of `L` in `G i` is compact and contains `K i`, through the elements of the product
    -- that are trivial away from `i`.
    refine (hK i).2 (isCompact_map hL (Pi.evalMonoidHom G i) (continuous_apply i))
      (fun k hk ↦ ?_) (mem_map_of_mem _ hg)
    exact ⟨Pi.mulSingle i k, hle ((mulSingle_mem_pi i k).2 fun _ ↦ hk), Pi.mulSingle_eq_same i k⟩

/-- **A product of subgroups is maximal compact exactly when every factor is.** The index type may
be infinite. -/
theorem maximal_isCompact_pi_iff {K : ∀ i, Subgroup (G i)} :
    Maximal (fun U : Subgroup (∀ i, G i) ↦ IsCompact (U : Set (∀ i, G i))) (pi Set.univ K) ↔
      ∀ i, Maximal (fun U : Subgroup (G i) ↦ IsCompact (U : Set (G i))) (K i) := by
  classical
  refine ⟨fun h i ↦ ?_, maximal_isCompact_pi⟩
  have hK (j : ι) : IsCompact (K j : Set (G j)) := by
    simpa only [coe_pi, Set.eval_image_univ_pi ⟨1, fun i _ ↦ (K i).one_mem⟩] using
      h.1.image (continuous_apply j)
  refine ⟨hK i, fun U hU hle g hg ↦ ?_⟩
  -- Replacing the factor `K i` by `U` gives a compact subgroup containing the product.
  have hle' : pi Set.univ K ≤ pi Set.univ (Function.update K i U) := fun x hx j _ ↦
    (le_update_iff.2 ⟨hle, fun _ _ ↦ le_rfl⟩ : K ≤ Function.update K i U) j (hx j trivial)
  have hc : IsCompact (pi Set.univ (Function.update K i U) : Set (∀ i, G i)) := by
    rw [coe_pi]
    refine isCompact_univ_pi fun j ↦ ?_
    obtain rfl | hj := eq_or_ne j i
    · simpa using hU
    · simpa [hj] using hK j
  exact (mulSingle_mem_pi i g).1 (h.2 hc hle' ((mulSingle_mem_pi i g).2 fun _ ↦ by simpa using hg))
    trivial

/-- **The maximal compact subgroups of a product `∏ i, G i` are the products of maximal compact
subgroups** of the factors. The index type may be infinite. -/
theorem maximal_isCompact_iff_exists_eq_pi {U : Subgroup (∀ i, G i)} :
    Maximal (fun U : Subgroup (∀ i, G i) ↦ IsCompact (U : Set (∀ i, G i))) U ↔
      ∃ K : ∀ i, Subgroup (G i),
        (∀ i, Maximal (fun U : Subgroup (G i) ↦ IsCompact (U : Set (G i))) (K i)) ∧
          U = pi Set.univ K := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hU : U = pi Set.univ fun i ↦ U.map (Pi.evalMonoidHom G i) := by
      refine h.eq_of_le ?_ fun x hx i _ ↦ ⟨x, hx, rfl⟩
      rw [coe_pi]
      exact isCompact_univ_pi fun i ↦ isCompact_map h.1 _ (continuous_apply i)
    exact ⟨_, maximal_isCompact_pi_iff.1 (hU ▸ h), hU⟩
  · rintro ⟨K, hK, rfl⟩
    exact maximal_isCompact_pi hK

end Pi

section CompactOpen

variable [IsTopologicalGroup G] [Nonempty (TauCeti.CompactOpenSubgroup G)]

/-- **Maximal compact subgroups are open** in a topological group which has a compact open
subgroup, for instance a locally profinite group. -/
theorem isOpen_of_maximal_isCompact {K : Subgroup G}
    (hK : Maximal (fun U : Subgroup G ↦ IsCompact (U : Set G)) K) : IsOpen (K : Set G) := by
  obtain ⟨U, hU⟩ := exists_compactOpenSubgroup_ge hK.1
  rw [hK.eq_of_le U.isCompact' hU]
  exact U.isOpen'

end CompactOpen

end Subgroup
