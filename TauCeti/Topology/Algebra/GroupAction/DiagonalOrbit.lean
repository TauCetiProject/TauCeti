/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.Transitive
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.Algebra.GroupAction.DiagonalOrbits
import TauCeti.Topology.Algebra.GroupAction.LocallyClosedOrbit
import TauCeti.Topology.DiscreteSubset

/-!
# Closed diagonal orbits and their stabilizer quotients

Suppose a topological group acts transitively on `X` and also acts on `Y`.
The fiber of the orbit of `(x, y)` over `x` is the orbit of `y` under the
stabilizer of `x`. Pulling the diagonal orbit back to `G × Y` lets us test
closedness on this one fiber.

For a homogeneous space and an exterior power representation, this gives
the properness step for the map from the quotient by the common stabilizer.
The proof uses the open mapping theorem for the closed diagonal orbit.

## References

N. A. Shah, *Unipotent flows on homogeneous spaces* (1994), Theorem 2.23,
pp. 25–26. Shah proves properness by lifting compact sets.
-/

public section

open Set MulAction Topology

namespace TauCeti

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [TopologicalSpace Y] [ContinuousSMul G Y]

/-- If the orbit map at `x` is an open quotient map, closedness of the
diagonal orbit is equivalent to closedness of its fiber at `x`. -/
theorem isClosed_orbit_prod_iff (x : X) (y : Y)
    (hq : IsOpenQuotientMap fun g : G ↦ g • x) :
    IsClosed (orbit G (x, y)) ↔ IsClosed (orbit (stabilizer G x) y) := by
  constructor
  · intro h
    have he : orbit (stabilizer G x) y = (fun z ↦ (x, z)) ⁻¹' orbit G (x, y) := by
      ext z
      simpa only [mem_preimage, one_smul, inv_one] using
        (TauCeti.MulAction.mem_orbit_prod_iff x y z (1 : G)).symm
    rw [he]
    exact h.preimage (continuous_const.prodMk continuous_id)
  · intro h
    have he : Prod.map (fun g : G ↦ g • x) (id : Y → Y) ⁻¹' orbit G (x, y) =
        (fun p : G × Y ↦ p.1⁻¹ • p.2) ⁻¹' orbit (stabilizer G x) y := by
      ext ⟨g, z⟩
      exact TauCeti.MulAction.mem_orbit_prod_iff x y z g
    apply (hq.prodMap (IsOpenQuotientMap.id (X := Y))).isQuotientMap.isClosed_preimage.mp
    rw [he]
    exact h.preimage (continuous_fst.inv.smul continuous_snd)

/-- The second coordinates of representatives over a compact set form
a closed set when the stabilizer orbit is closed. -/
theorem isClosed_smul_setOf_smul_mem_of_isCompact (x : X) (y : Y)
    (hq : IsOpenQuotientMap fun g : G ↦ g • x)
    (h : IsClosed (orbit (stabilizer G x) y)) {K : Set X} (hK : IsCompact K) :
    IsClosed {z : Y | ∃ g : G, g • x ∈ K ∧ g • y = z} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have he : {z : Y | ∃ g : G, g • x ∈ K ∧ g • y = z} =
      Prod.snd '' ((fun p : K × Y ↦ (p.1.val, p.2)) ⁻¹' orbit G (x, y)) := by
    ext z
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨(⟨g • x, hg⟩, g • y), ⟨g, Prod.smul_mk g x y⟩, rfl⟩
    · rintro ⟨⟨b, w⟩, ⟨g, hg⟩, rfl⟩
      obtain ⟨hx, hy⟩ := Prod.mk.inj ((Prod.smul_mk g x y).symm.trans hg)
      exact ⟨g, hx.symm ▸ b.property, hy⟩
  rw [he]
  exact isClosedMap_snd_of_compactSpace _
    (((isClosed_orbit_prod_iff x y hq).mpr h).preimage
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd))

variable [SigmaCompactSpace G] [T2Space X] [LocallyCompactSpace X] [ContinuousSMul G X]

variable [IsPretransitive G X] [LocallyCompactSpace Y] [T2Space Y]

/-- The quotient by the common stabilizer maps properly to the product
exactly when the stabilizer of the first point has closed orbit at the second. -/
theorem isProperMap_ofQuotientStabilizer_prod_iff (x : X) (y : Y) :
    IsProperMap (ofQuotientStabilizer G (x, y)) ↔ IsClosed (orbit (stabilizer G x) y) := by
  rw [← isClosed_orbit_prod_iff x y (isOpenQuotientMap_smul_of_sigmaCompact G x)]
  have he : range (ofQuotientStabilizer G (x, y)) = orbit G (x, y) := by
    rw [range_eq_orbit (ofQuotientStabilizer_smul G (x, y)), ofQuotientStabilizer_mk, one_smul]
  rw [← he]
  refine ⟨fun h ↦ h.isClosed_range, fun h ↦ ?_⟩
  have emb := isEmbedding_of_isLocallyClosed_range (injective_ofQuotientStabilizer G (x, y))
    (ofQuotientStabilizer_smul G (x, y)) h.isLocallyClosed
  exact IsClosedEmbedding.isProperMap ⟨emb, h⟩

/-- Finiteness in each compact set gives a closed discrete stabilizer orbit
and a proper map from the common stabilizer quotient. -/
theorem isDiscrete_and_isProperMap_of_finite_inter_orbit_stabilizer (x : X) (y : Y)
    (hf : ∀ K : Set Y, IsCompact K → (orbit (stabilizer G x) y ∩ K).Finite) :
    IsDiscrete (orbit (stabilizer G x) y) ∧ IsProperMap (ofQuotientStabilizer G (x, y)) := by
  rw [isProperMap_ofQuotientStabilizer_prod_iff, and_comm,
    isClosed_and_isDiscrete_iff_forall_finite_inter]
  intro z
  obtain ⟨K, hc, hK⟩ := exists_compact_mem_nhds z
  exact ⟨K, hK, hf K hc⟩

/-- For a closed subgroup `Γ`, local finiteness of `Γ • y` gives
properness of the map induced by `g ↦ (gΓ, g • y)`. -/
theorem isClosed_and_isDiscrete_and_isProperMap_ofQuotientStabilizer_mk_one_prod
    [LocallyCompactSpace G]
    (Γ : Subgroup G) [IsClosed (Γ : Set G)] (y : Y)
    (hf : ∀ K : Set Y, IsCompact K → (orbit Γ y ∩ K).Finite) :
    IsClosed (orbit Γ y) ∧ IsDiscrete (orbit Γ y) ∧
      IsProperMap (ofQuotientStabilizer G (((1 : G) : G ⧸ Γ), y)) := by
  have h := isDiscrete_and_isProperMap_of_finite_inter_orbit_stabilizer
    (G := G) ((1 : G) : G ⧸ Γ) y (by rwa [stabilizer_quotient])
  have hc := (isProperMap_ofQuotientStabilizer_prod_iff _ _).mp h.2
  rw [stabilizer_quotient] at hc h
  exact ⟨hc, h⟩

end TauCeti
