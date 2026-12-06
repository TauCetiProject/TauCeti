/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import TauCeti.GroupTheory.Commutator
public import TauCeti.Topology.Algebra.Group.Profinite.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic

/-!
# A central copy of `ℤ_p` in a finite-by-`ℤ_p` profinite group

Let `Q` be a profinite group with a continuous surjection `φ : Q → ℤ_p` (written multiplicatively)
whose kernel is finite. Then `Q` contains an open subgroup `P` that is **central**, is
topologically isomorphic to `ℤ_p`, and is carried by `φ` isomorphically onto the open subgroup
`p ^ m ℤ_p` for some `m` (`TauCeti.exists_openSubgroup_le_center_of_finite_ker`).

The typical example is the quotient `G ⧸ J` of a profinite group `G` with a normal subgroup `H`,
`G ⧸ H ≅ ℤ_p`, by a normal subgroup `J ≤ H` of `G` that is open in `H`: the kernel of
`G ⧸ J → G ⧸ H` is the finite group `H ⧸ J` (`TauCeti.exists_openSubgroup_quotient_le_center`).
In the Iwasawa algebra `ℤ_p[[G ⧸ J]]` the completed group algebra `ℤ_p[[P]]` is then a central
subalgebra (`TauCeti.completedGroupAlgebra.range_map_le_center`), embedded injectively
(`TauCeti.completedGroupAlgebra.map_subtype_injective`), isomorphic to the power-series ring
`ℤ_p⟦X⟧` (`TauCeti.completedGroupAlgebra.powerSeriesCoordinate`), and the whole algebra is finite
free over it (`TauCeti.completedGroupAlgebra.free_of_isOpen`). This is how Coates, Fukaya, Kato,
Sujatha and Venjakob reduce questions about the canonical Ore set of `ℤ_p[[G]]` to algebra over a
central power-series ring.

The construction is short. A finite subgroup of a profinite group meets some open normal subgroup
trivially (`TauCeti.exists_openNormalSubgroup_inf_eq_bot`), and an open normal subgroup `W` meeting
the kernel of a homomorphism to a commutative group trivially is central, since its commutators with
`Q` lie both in `W` and in that kernel (`Subgroup.le_center_of_inf_commutator_eq_bot`). Intersecting
`W` with the preimage of a level `p ^ m ℤ_p` contained in the open subgroup `φ(W)` gives `P`. The
argument needs no Sylow subgroup and no lift of a topological generator of `ℤ_p`.

## Main results

* `TauCeti.exists_openNormalSubgroup_inf_eq_bot`: a finite subgroup of a profinite group meets some
  open normal subgroup trivially.
* `TauCeti.exists_openSubgroup_le_center_of_finite_ker`: a profinite group mapping onto `ℤ_p` with
  finite kernel has an open central subgroup `P ≅ ℤ_p` on which the map is `t ↦ p ^ m t`.
* `TauCeti.exists_openSubgroup_quotient_le_center`: the case of the quotient `G ⧸ J`.

## References

* J. Coates, T. Fukaya, K. Kato, R. Sujatha, O. Venjakob, *The `GL₂` main conjecture for elliptic
  curves without complex multiplication*, Publ. Math. IHÉS 101 (2005), §2, equation (5).
-/

public section

namespace TauCeti

variable {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
  [TotallyDisconnectedSpace Q]

/-- **A finite subgroup of a profinite group meets some open normal subgroup trivially**: the
finite set of its nontrivial elements is closed and misses `1`, so its complement contains an open
normal subgroup. -/
theorem exists_openNormalSubgroup_inf_eq_bot {N : Subgroup Q} (hN : (N : Set Q).Finite) :
    ∃ W : OpenNormalSubgroup Q, W.toSubgroup ⊓ N = ⊥ := by
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hN.sdiff (t := {1})).isClosed.isOpen_compl (fun h ↦ h.2 rfl)
  refine ⟨W, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  by_contra hx1
  exact hW hx.1 ⟨hx.2, hx1⟩

variable {p : ℕ} [Fact p.Prime]

/-- **A central copy of `ℤ_p`.** Let `φ : Q → ℤ_p` be a continuous surjective homomorphism, with
finite kernel, from a profinite group `Q` onto the additive group of the `p`-adic integers, written
multiplicatively. Then `Q` has an open subgroup `P` contained in the centre of `Q`, together with a
topological isomorphism `e : ℤ_p ≃ P` and an exponent `m` such that `φ (e t) = t ^ p ^ m`, that is
`p ^ m t` additively. In particular `φ` maps `P` isomorphically onto the open subgroup
`p ^ m ℤ_p`. -/
theorem exists_openSubgroup_le_center_of_finite_ker (φ : Q →ₜ* Multiplicative ℤ_[p])
    (hφ : Function.Surjective φ) (hker : ((φ : Q →* Multiplicative ℤ_[p]).ker : Set Q).Finite) :
    ∃ (P : OpenSubgroup Q) (m : ℕ) (e : Multiplicative ℤ_[p] ≃ₜ* P),
      P.toSubgroup ≤ Subgroup.center Q ∧ ∀ t, φ (e t) = t ^ p ^ m := by
  set f : Q →* Multiplicative ℤ_[p] := (φ : Q →* Multiplicative ℤ_[p])
  -- An open normal subgroup `W` meeting the finite kernel trivially is central.
  obtain ⟨W, hWker⟩ := exists_openNormalSubgroup_inf_eq_bot hker
  have hWc : W.toSubgroup ≤ Subgroup.center Q :=
    Subgroup.le_center_of_inf_commutator_eq_bot
      (eq_bot_iff.mpr (hWker ▸ inf_le_inf_left _ (Group.Abelianization.commutator_le_ker f)))
  -- Its image `φ(W)` is compact, hence closed, and of finite index, hence open; so it contains a
  -- level `p ^ m ℤ_p`.
  have hWopen : IsOpen (W.toSubgroup.map f : Set (Multiplicative ℤ_[p])) := by
    have : W.toSubgroup.FiniteIndex := W.toOpenSubgroup.finiteIndex_of_finite_quotient
    have : (W.toSubgroup.map f).FiniteIndex := Subgroup.FiniteIndex.map_of_surjective _ hφ
    refine Subgroup.isOpen_of_isClosed_of_finiteIndex _ ?_
    rw [Subgroup.coe_map]
    exact ((W.toOpenSubgroup.isClosed.isCompact).image φ.continuous).isClosed
  obtain ⟨m, hm⟩ := exists_padicIntLevel_le p ⟨_, hWopen⟩
  -- `P` is the part of `W` lying over that level.
  let P : OpenSubgroup Q :=
    W.toOpenSubgroup ⊓ (padicIntLevel p m).toOpenSubgroup.comap f φ.continuous
  have hPW : P.toSubgroup ≤ W.toSubgroup := fun x hx ↦ hx.1
  -- On `P`, `φ` is a continuous bijection onto the level, from a compact space.
  let χ : P →* padicIntLevel p m :=
    (f.comp P.toSubgroup.subtype).codRestrict (padicIntLevel p m).toSubgroup fun x ↦ x.property.2
  have hχ : Function.Bijective χ := by
    refine ⟨fun x y hxy ↦ Subtype.ext ?_, fun y ↦ ?_⟩
    · have hfxy : f x = f y := congrArg Subtype.val hxy
      have hmem : (x : Q) * (y : Q)⁻¹ ∈ W.toSubgroup ⊓ f.ker :=
        ⟨Subgroup.mul_mem _ (hPW x.property) (Subgroup.inv_mem _ (hPW y.property)),
          f.mem_ker.mpr (by rw [map_mul, map_inv, hfxy, mul_inv_cancel])⟩
      rw [hWker, Subgroup.mem_bot, mul_inv_eq_one] at hmem
      exact hmem
    · obtain ⟨x, hxW, hx⟩ := hm y.property
      exact ⟨⟨x, hxW, OpenSubgroup.mem_comap.mpr (hx ▸ y.property)⟩, Subtype.ext hx⟩
  have : CompactSpace P := isCompact_iff_compactSpace.mp P.isClosed.isCompact
  have hχc : Continuous χ := (φ.continuous.comp continuous_subtypeVal).subtype_mk _
  let χe : P ≃ₜ* padicIntLevel p m :=
    ContinuousMulEquiv.mk (MulEquiv.ofBijective χ hχ) hχc
      (hχc.continuous_symm_of_equiv_compact_to_t2 (f := (MulEquiv.ofBijective χ hχ).toEquiv))
  -- By construction `χe` is `φ` on `P`; composing its inverse with multiplication by `p ^ m`,
  -- `ℤ_p ≃ p ^ m ℤ_p`, gives the isomorphism.
  have hχe : ∀ y : P, (χe y : Multiplicative ℤ_[p]) = φ y := fun _ ↦ rfl
  refine ⟨P, m, (padicIntLevelEquiv p m).trans χe.symm, hPW.trans hWc, fun t ↦ ?_⟩
  rw [ContinuousMulEquiv.trans_apply, ← hχe, χe.apply_symm_apply, coe_padicIntLevelEquiv_apply]

/-- **A central copy of `ℤ_p` in `G ⧸ J`.** Let `G` be a profinite group, `H` a normal subgroup with
a topological isomorphism `e : G ⧸ H ≃ ℤ_p`, and `J ≤ H` a normal subgroup of `G` that is open in
`H`. Then `G ⧸ J` has an open subgroup `P` contained in its centre, with a topological isomorphism
`e' : ℤ_p ≃ P` and an exponent `m` such that `G ⧸ J → G ⧸ H ≃ ℤ_p` sends `e' t` to `t ^ p ^ m`.
In particular `P` maps isomorphically onto an open subgroup of `G ⧸ H`. -/
theorem exists_openSubgroup_quotient_le_center {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {H : Subgroup G}
    [H.Normal] (e : G ⧸ H ≃ₜ* Multiplicative ℤ_[p]) {J : Subgroup G} [J.Normal] (hJH : J ≤ H)
    (hJ : IsOpen (J.subgroupOf H : Set H)) :
    ∃ (P : OpenSubgroup (G ⧸ J)) (m : ℕ) (e' : Multiplicative ℤ_[p] ≃ₜ* P),
      P.toSubgroup ≤ Subgroup.center (G ⧸ J) ∧
        ∀ t, e (TauCeti.QuotientGroup.mapOfLE hJH (e' t)) = t ^ p ^ m := by
  -- `H` is closed, as `G ⧸ H ≅ ℤ_p` is Hausdorff, and `J` is closed in `H`, hence in `G`; so
  -- `G ⧸ J` is profinite.
  have : T2Space (G ⧸ H) := e.toHomeomorph.isEmbedding.t2Space
  have hH : IsClosed (H : Set G) := QuotientGroup.t1Space_iff.mp inferInstance
  have : IsClosed (J : Set G) := by
    have hJ' : (J : Set G) = Subtype.val '' (J.subgroupOf H : Set H) := by
      ext x
      exact ⟨fun hx ↦ ⟨⟨x, hJH hx⟩, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
    rw [hJ']
    exact hH.isClosedEmbedding_subtypeVal.isClosedMap _ ((J.subgroupOf H).isClosed_of_isOpen hJ)
  -- The map `G ⧸ J → ℤ_p` is surjective, and its kernel is the image of the finite group
  -- `H ⧸ J`.
  let φ : G ⧸ J →ₜ* Multiplicative ℤ_[p] :=
    e.toContinuousMonoidHom.comp (TauCeti.QuotientGroup.mapOfLEContinuousMonoidHom hJH)
  have hφ : ∀ g : G, φ g = e g := fun g ↦ by
    simp [φ, TauCeti.QuotientGroup.mapOfLEContinuousMonoidHom_mk]
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have : Finite (H ⧸ J.subgroupOf H) := (J.subgroupOf H).quotient_finite_of_isOpen hJ
  let ι : H ⧸ J.subgroupOf H →* G ⧸ J := QuotientGroup.map (J.subgroupOf H) J H.subtype le_rfl
  have hker : ((φ : G ⧸ J →* Multiplicative ℤ_[p]).ker : Set (G ⧸ J)) ⊆ Set.range ι := by
    rintro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have hg : (g : G ⧸ H) = 1 :=
      e.injective (by rw [map_one, ← hφ]; exact MonoidHom.mem_ker.mp hx)
    exact ⟨(⟨g, (QuotientGroup.eq_one_iff g).mp hg⟩ : H), rfl⟩
  obtain ⟨P, m, e', hP, he'⟩ := exists_openSubgroup_le_center_of_finite_ker φ
    (fun y ↦ by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (e.symm y)
      exact ⟨g, by rw [hφ, hg, ContinuousMulEquiv.apply_symm_apply]⟩)
    ((Set.finite_range ι).subset hker)
  refine ⟨P, m, e', hP, fun t ↦ ?_⟩
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (e' t : G ⧸ J)
  rw [← hg, TauCeti.QuotientGroup.mapOfLE_mk, ← hφ, hg, he']

end TauCeti
