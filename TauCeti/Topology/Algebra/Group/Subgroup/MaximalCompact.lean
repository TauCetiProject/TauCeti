/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Maximal compact subgroups of products, and their openness

A *maximal compact subgroup* of a group with a topology is a maximal element among the subgroups
whose underlying set is compact. This file determines the maximal compact subgroups of a product:
they are the products of maximal compact subgroups of the factors, for binary products and for
products over any index type.

If a topological group has a compact open subgroup, for instance if it is locally profinite, then
every compact subgroup is contained in a compact open one. So its maximal compact subgroups are
open.

Maximal compact subgroups need not exist, for example in the additive group of `ℚ_p`, which is the
union of its compact subgroups `p⁻ⁿ ℤ_p` and is not compact.

## Main results

* `Subgroup.maximal_isCompact_comap_iff`: maximal compact subgroups correspond under isomorphisms
  of topological groups.
* `Subgroup.maximal_isCompact_prod_iff`, `Subgroup.maximal_isCompact_pi_iff`: a product of
  subgroups is maximal compact exactly when every factor is.
* `Subgroup.maximal_isCompact_iff_exists_eq_prod`, `Subgroup.maximal_isCompact_iff_exists_eq_pi`:
  every maximal compact subgroup of a product is a product of maximal compact subgroups.
* `Subgroup.exists_compactOpenSubgroup_ge`: a compact subgroup lies in a compact open one, if there
  is any compact open subgroup.
* `Subgroup.isOpen_of_maximal_isCompact`: then maximal compact subgroups are open.
-/

public section

open Topology
open scoped Pointwise

namespace Subgroup

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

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
      have := h.1.image continuous_fst
      rwa [coe_prod, Set.fst_image_prod _ ⟨1, L.one_mem⟩] at this
    have hL : IsCompact (L : Set H) := by
      have := h.1.image continuous_snd
      rwa [coe_prod, Set.snd_image_prod ⟨1, K.one_mem⟩] at this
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

/-- **A product of subgroups is maximal compact exactly when every factor is.** The index type may
be infinite. -/
theorem maximal_isCompact_pi_iff {K : ∀ i, Subgroup (G i)} :
    Maximal (fun U : Subgroup (∀ i, G i) ↦ IsCompact (U : Set (∀ i, G i))) (pi Set.univ K) ↔
      ∀ i, Maximal (fun U : Subgroup (G i) ↦ IsCompact (U : Set (G i))) (K i) := by
  classical
  refine ⟨fun h i ↦ ?_, maximal_isCompact_pi⟩
  have hK (j : ι) : IsCompact (K j : Set (G j)) := by
    convert isCompact_map h.1 (Pi.evalMonoidHom G j) (continuous_apply j)
    refine le_antisymm (fun g hg ↦ ⟨Pi.mulSingle j g, (mulSingle_mem_pi j g).2 fun _ ↦ hg,
      Pi.mulSingle_eq_same j g⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx j trivial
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

/-- **Every compact subgroup is contained in a compact open subgroup**, in a topological group
which has a compact open subgroup, for instance a locally profinite group. -/
theorem exists_compactOpenSubgroup_ge {K : Subgroup G} (hK : IsCompact (K : Set G)) :
    ∃ U : TauCeti.CompactOpenSubgroup G, K ≤ U.toSubgroup := by
  obtain ⟨V⟩ := ‹Nonempty (TauCeti.CompactOpenSubgroup G)›
  -- The stabilizer of the compact open set `K V` under left translation contains `K`. It is open,
  -- hence closed, and it is contained in `K V` since `1 ∈ K V`.
  have hc : IsCompact ((K : Set G) * (V : Set G)) := hK.mul V.isCompact'
  let S := MulAction.stabilizer G ((K : Set G) * (V : Set G))
  have hS : IsOpen (S : Set G) := hc.isOpen_stabilizer V.isOpen'.mul_left
  have hsub : (S : Set G) ⊆ (K : Set G) * (V : Set G) := fun s hs ↦ by
    have h := Set.smul_mem_smul_set (a := s)
      (Set.mul_mem_mul K.one_mem V.one_mem' : (1 : G) * 1 ∈ (K : Set G) * (V : Set G))
    rwa [MulAction.mem_stabilizer_iff.1 hs, mul_one, smul_eq_mul, mul_one] at h
  refine ⟨⟨⟨S, hS⟩, hc.of_isClosed_subset (S.isClosed_of_isOpen hS) hsub⟩, fun k hk ↦ ?_⟩
  exact MulAction.mem_stabilizer_iff.2 (by rw [← smul_mul_assoc, smul_coe_set hk])

/-- **Maximal compact subgroups are open** in a topological group which has a compact open
subgroup, for instance a locally profinite group. -/
theorem isOpen_of_maximal_isCompact {K : Subgroup G}
    (hK : Maximal (fun U : Subgroup G ↦ IsCompact (U : Set G)) K) : IsOpen (K : Set G) := by
  obtain ⟨U, hU⟩ := exists_compactOpenSubgroup_ge hK.1
  rw [hK.eq_of_le U.isCompact' hU]
  exact U.isOpen'

end CompactOpen

end Subgroup
