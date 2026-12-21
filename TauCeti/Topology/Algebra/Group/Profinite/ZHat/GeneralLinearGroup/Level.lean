/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Find
public import Mathlib.GroupTheory.Index
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.GeneralLinearGroup.Basic

/-!
# The level of an open subgroup of `GL ι ℤ̂`

Every open subgroup `H` of `GL ι ℤ̂` contains a principal congruence subgroup `Γ(N)`
(`TauCeti.zHat.exists_congruenceSubgroup_le`), and its **level** is the least positive `N` for
which it does. Because `Γ(m) ⊔ Γ(n) = Γ(gcd m n)`, the positive `N` with `Γ(N) ≤ H` are exactly
the multiples of the level. For any such `N`, `H` is the full preimage of its image in the finite
group `GL ι (ZMod N)`, has the same index as that image, and the open subgroups containing `Γ(N)`
correspond exactly to the subgroups of `GL ι (ZMod N)` (the correspondence theorem
`MonoidHom.openSubgroupComapOrderIsoOfSurjective` for reduction modulo `N`). So every question
about an open subgroup of `GL₂(ℤ̂)` (its index, its conjugates, its intersections) can be read off
a finite group at a multiple of its level, and the level itself is the smallest such modulus.

## Main definitions

* `TauCeti.zHat.level H`: the least `N : ℕ+` with `Γ(N) ≤ H`.
* `TauCeti.zHat.openSubgroupOfZMod N K`: the preimage in `GL ι ℤ̂` of a subgroup `K` of
  `GL ι (ZMod N)`, an open subgroup containing `Γ(N)`.
* `TauCeti.zHat.openSubgroupOrderIso N`: the correspondence between open subgroups of `GL ι ℤ̂`
  containing `Γ(N)` and subgroups of `GL ι (ZMod N)`.

## Main results

* `TauCeti.zHat.congruenceSubgroup_le_iff_level_dvd`: `Γ(N) ≤ H` exactly when the level of `H`
  divides `N`.
* `TauCeti.zHat.level_eq_one_iff`: the level is `1` exactly for the whole group.
* `TauCeti.zHat.level_inf`: the level of `H ⊓ K` is the least common multiple of the levels.
* `TauCeti.zHat.level_comap_conj`: the level is invariant under conjugation.
* `TauCeti.zHat.level_congruenceSubgroup`: when `ι` has two indices, `Γ(n)` has level `n`.
* `TauCeti.zHat.comap_map_generalLinearGroupMap_toZMod_eq_iff`,
  `TauCeti.zHat.index_map_generalLinearGroupMap_toZMod`: `Γ(N) ≤ H` exactly when `H` is the
  preimage of its image modulo `N`, and then the index of `H` is the index of that image.

## References

* D. Zywina, *On the possible images of the mod ℓ representations associated to elliptic curves
  over ℚ*, arXiv:1508.07660, §1.
* J. Rouse, A. V. Sutherland, D. Zureick-Brown, *ℓ-adic images of Galois for elliptic curves over
  ℚ*, Forum Math. Sigma 10 (2022), §2.
-/

public section

open Matrix TauCeti TauCeti.zHat

universe u

/-! ### Open subgroups from finite level -/

namespace TauCeti.zHat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **preimage of a subgroup at level `N`**: for a subgroup `K` of `GL ι (ZMod N)`, the open
subgroup of `GL ι ℤ̂` of the elements whose reduction modulo `N` lies in `K`. It is open because
reduction modulo `N` is continuous into a discrete group, where `K` is open. -/
noncomputable def openSubgroupOfZMod (N : ℕ+) (K : Subgroup (GL ι (ZMod N))) :
    OpenSubgroup (GL ι (Additive zHat.{u})) :=
  OpenSubgroup.comap (GeneralLinearGroup.map (toZMod N))
    (continuous_generalLinearGroupMap_toZMod ι N) ⟨K, isOpen_discrete _⟩

/-- An element lies in the preimage of `K` exactly when its reduction modulo `N` lies in `K`. -/
@[simp]
theorem mem_openSubgroupOfZMod {N : ℕ+} {K : Subgroup (GL ι (ZMod N))}
    {g : GL ι (Additive zHat.{u})} :
    g ∈ openSubgroupOfZMod N K ↔ GeneralLinearGroup.map (toZMod N) g ∈ K :=
  Iff.rfl

/-- The preimage of `K` at level `N`, as a subgroup, is the comap of `K` along reduction
modulo `N`. -/
theorem toSubgroup_openSubgroupOfZMod (N : ℕ+) (K : Subgroup (GL ι (ZMod N))) :
    (openSubgroupOfZMod.{u} N K : Subgroup (GL ι (Additive zHat.{u}))) =
      K.comap (GeneralLinearGroup.map (toZMod N)) :=
  (rfl)

/-- The preimage of a subgroup at level `N` contains `Γ(N)`. -/
theorem congruenceSubgroup_le_openSubgroupOfZMod (N : ℕ+) (K : Subgroup (GL ι (ZMod N))) :
    (congruenceSubgroup.{u} ι N).toSubgroup ≤ openSubgroupOfZMod N K := fun g hg ↦ by
  have hg' : GeneralLinearGroup.map (toZMod N) g = 1 := mem_congruenceSubgroup.mp hg
  rw [OpenSubgroup.mem_toSubgroup, mem_openSubgroupOfZMod, hg']
  exact K.one_mem

/-- Taking the preimage at level `N` is order-preserving and reflects the order. -/
@[simp]
theorem openSubgroupOfZMod_le_openSubgroupOfZMod_iff {N : ℕ+} {K L : Subgroup (GL ι (ZMod N))} :
    openSubgroupOfZMod.{u} N K ≤ openSubgroupOfZMod N L ↔ K ≤ L := by
  rw [← OpenSubgroup.toSubgroup_le, toSubgroup_openSubgroupOfZMod, toSubgroup_openSubgroupOfZMod]
  exact Subgroup.comap_le_comap_of_surjective (generalLinearGroupMap_toZMod_surjective ι N)

/-- The image modulo `N` of the preimage of `K` is `K`, since reduction modulo `N` is surjective. -/
@[simp]
theorem map_openSubgroupOfZMod (N : ℕ+) (K : Subgroup (GL ι (ZMod N))) :
    (openSubgroupOfZMod.{u} N K : Subgroup (GL ι (Additive zHat.{u}))).map
      (GeneralLinearGroup.map (toZMod N)) = K := by
  rw [toSubgroup_openSubgroupOfZMod]
  exact Subgroup.map_comap_eq_self_of_surjective (generalLinearGroupMap_toZMod_surjective ι N) K

/-- The index of the preimage of `K` is the index of `K` in `GL ι (ZMod N)`. -/
@[simp]
theorem index_openSubgroupOfZMod (N : ℕ+) (K : Subgroup (GL ι (ZMod N))) :
    (openSubgroupOfZMod.{u} N K : Subgroup (GL ι (Additive zHat.{u}))).index = K.index := by
  rw [toSubgroup_openSubgroupOfZMod]
  exact K.index_comap_of_surjective (generalLinearGroupMap_toZMod_surjective ι N)

variable (ι) in
/-- The preimage of the trivial subgroup at level `N` is the principal congruence subgroup
`Γ(N)`. -/
@[simp]
theorem openSubgroupOfZMod_bot (N : ℕ+) :
    openSubgroupOfZMod.{u} N (⊥ : Subgroup (GL ι (ZMod N))) =
      (congruenceSubgroup.{u} ι N).toOpenSubgroup :=
  OpenSubgroup.toSubgroup_injective <| by
    rw [toSubgroup_openSubgroupOfZMod, MonoidHom.comap_bot, ker_generalLinearGroupMap_toZMod]

variable (ι) in
/-- The preimage of the whole group at level `N` is the whole group. -/
@[simp]
theorem openSubgroupOfZMod_top (N : ℕ+) :
    openSubgroupOfZMod.{u} N (⊤ : Subgroup (GL ι (ZMod N))) = ⊤ :=
  OpenSubgroup.toSubgroup_injective <| by
    rw [toSubgroup_openSubgroupOfZMod, Subgroup.comap_top, OpenSubgroup.toSubgroup_top]

/-- Taking the preimage at level `N` commutes with intersections. -/
@[simp]
theorem openSubgroupOfZMod_inf (N : ℕ+) (K L : Subgroup (GL ι (ZMod N))) :
    openSubgroupOfZMod.{u} N (K ⊓ L) = openSubgroupOfZMod N K ⊓ openSubgroupOfZMod N L :=
  OpenSubgroup.toSubgroup_injective <| by
    rw [OpenSubgroup.toSubgroup_inf, toSubgroup_openSubgroupOfZMod, toSubgroup_openSubgroupOfZMod,
      toSubgroup_openSubgroupOfZMod, Subgroup.comap_inf]

/-! ### The level -/

open scoped Classical in
/-- The **level** of an open subgroup `H` of `GL ι ℤ̂`: the least positive integer `N` such that
`H` contains the principal congruence subgroup `Γ(N)`, which exists by
`TauCeti.zHat.exists_congruenceSubgroup_le`. The `N` with `Γ(N) ≤ H` are exactly the multiples of
the level (`TauCeti.zHat.congruenceSubgroup_le_iff_level_dvd`). -/
noncomputable def level (H : OpenSubgroup (GL ι (Additive zHat.{u}))) : ℕ+ :=
  PNat.find (exists_congruenceSubgroup_le ι H)

variable {H K : OpenSubgroup (GL ι (Additive zHat.{u}))}

variable (H) in
/-- An open subgroup contains the principal congruence subgroup of its level. -/
theorem congruenceSubgroup_level_le :
    (congruenceSubgroup.{u} ι (level H)).toSubgroup ≤ H.toSubgroup := by
  classical
  exact PNat.find_spec (exists_congruenceSubgroup_le ι H)

/-- The level is at most any `N` with `Γ(N) ≤ H`. -/
theorem level_le_of_congruenceSubgroup_le {N : ℕ+}
    (h : (congruenceSubgroup.{u} ι N).toSubgroup ≤ H.toSubgroup) : level H ≤ N := by
  classical
  exact PNat.find_min' (exists_congruenceSubgroup_le ι H) h

variable (H) in
/-- **The divisibility criterion.** An open subgroup `H` contains `Γ(N)` exactly when its level
divides `N`. -/
theorem congruenceSubgroup_le_iff_level_dvd (N : ℕ+) :
    (congruenceSubgroup.{u} ι N).toSubgroup ≤ H.toSubgroup ↔ level H ∣ N := by
  refine ⟨fun h ↦ ?_, fun h g hg ↦ congruenceSubgroup_level_le H
    (congruenceSubgroup_le_congruenceSubgroup ι (PNat.dvd_iff.mp h) hg)⟩
  -- `H` contains `Γ(level H) ⊔ Γ(N) = Γ(gcd (level H) N)`, so by minimality the level is this gcd.
  have hgcd : (congruenceSubgroup.{u} ι ((level H).gcd N)).toSubgroup ≤ H.toSubgroup := by
    rw [← congruenceSubgroup_sup_congruenceSubgroup, OpenNormalSubgroup.toSubgroup_sup]
    exact sup_le (congruenceSubgroup_level_le H) h
  have heq : (level H).gcd N = level H :=
    le_antisymm (PNat.le_of_dvd (PNat.gcd_dvd_left _ _)) (level_le_of_congruenceSubgroup_le hgcd)
  exact heq ▸ PNat.gcd_dvd_right _ _

/-- Two open subgroups containing the same principal congruence subgroups have the same level. -/
theorem level_eq_of_forall_congruenceSubgroup_le_iff
    (h : ∀ N : ℕ+, (congruenceSubgroup.{u} ι N).toSubgroup ≤ H.toSubgroup ↔
      (congruenceSubgroup.{u} ι N).toSubgroup ≤ K.toSubgroup) :
    level H = level K :=
  PNat.eq <| Nat.dvd_antisymm
    (PNat.dvd_iff.mp ((congruenceSubgroup_le_iff_level_dvd H _).mp
      ((h _).mpr (congruenceSubgroup_level_le K))))
    (PNat.dvd_iff.mp ((congruenceSubgroup_le_iff_level_dvd K _).mp
      ((h _).mp (congruenceSubgroup_level_le H))))

/-- A larger open subgroup has a level dividing the level of a smaller one. -/
theorem level_dvd_level_of_le (h : H ≤ K) : level K ∣ level H :=
  (congruenceSubgroup_le_iff_level_dvd K _).mp
    ((congruenceSubgroup_level_le H).trans (OpenSubgroup.toSubgroup_le.mpr h))

/-- **The level of an intersection** is the least common multiple of the levels. -/
theorem level_inf (H K : OpenSubgroup (GL ι (Additive zHat.{u}))) :
    level (H ⊓ K) = (level H).lcm (level K) := by
  refine PNat.eq <| Nat.dvd_antisymm ?_ ?_
  · rw [← PNat.dvd_iff, ← congruenceSubgroup_le_iff_level_dvd, OpenSubgroup.toSubgroup_inf,
      ← congruenceSubgroup_inf_congruenceSubgroup, OpenNormalSubgroup.toSubgroup_inf]
    exact inf_le_inf (congruenceSubgroup_level_le H) (congruenceSubgroup_level_le K)
  · rw [PNat.lcm_coe]
    exact Nat.lcm_dvd (PNat.dvd_iff.mp (level_dvd_level_of_le inf_le_left))
      (PNat.dvd_iff.mp (level_dvd_level_of_le inf_le_right))

/-- **Level one** is the whole group: `Γ(1) = GL ι ℤ̂`. -/
@[simp]
theorem level_eq_one_iff : level H = 1 ↔ H = ⊤ := by
  rw [← PNat.dvd_one_iff, ← congruenceSubgroup_le_iff_level_dvd, congruenceSubgroup_one,
    ← OpenSubgroup.toSubgroup_eq_top]
  exact top_le_iff

/-- The whole group has level `1`. -/
@[simp]
theorem level_top : level (⊤ : OpenSubgroup (GL ι (Additive zHat.{u}))) = 1 :=
  level_eq_one_iff.mpr rfl

/-- **The level is invariant under conjugation:** the preimage of `H` under conjugation by `g`,
that is `g⁻¹ H g`, has the same level as `H`. -/
@[simp]
theorem level_comap_conj (H : OpenSubgroup (GL ι (Additive zHat.{u})))
    (g : GL ι (Additive zHat.{u})) :
    level (H.comap (MulAut.conj g : GL ι (Additive zHat.{u}) →* GL ι (Additive zHat.{u}))
      (IsTopologicalGroup.continuous_conj g)) = level H := by
  -- `H` and `g⁻¹ H g` contain the same principal congruence subgroups, since these are normal.
  refine level_eq_of_forall_congruenceSubgroup_le_iff fun N ↦ ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · -- `x = g (g⁻¹ x g) g⁻¹` with `g⁻¹ x g ∈ Γ(N)`.
    have hx' := OpenSubgroup.mem_comap.mp (OpenSubgroup.mem_toSubgroup.mp
      (h ((congruenceSubgroup ι N).isNormal'.conj_mem x hx g⁻¹)))
    rw [MonoidHom.coe_ofClass, MulAut.conj_apply] at hx'
    exact OpenSubgroup.mem_toSubgroup.mpr (by simpa [mul_assoc] using hx')
  · refine OpenSubgroup.mem_toSubgroup.mpr (OpenSubgroup.mem_comap.mpr ?_)
    rw [MonoidHom.coe_ofClass, MulAut.conj_apply]
    exact OpenSubgroup.mem_toSubgroup.mp (h ((congruenceSubgroup ι N).isNormal'.conj_mem x hx g))

/-! ### Comparison with a finite level -/

variable (H) in
/-- **`H` is the preimage of its image modulo `N` exactly when `Γ(N) ≤ H`.** -/
theorem comap_map_generalLinearGroupMap_toZMod_eq_iff (N : ℕ+) :
    (H.toSubgroup.map (GeneralLinearGroup.map (toZMod N))).comap
        (GeneralLinearGroup.map (toZMod N)) = H.toSubgroup ↔
      (congruenceSubgroup.{u} ι N).toSubgroup ≤ H.toSubgroup := by
  rw [Subgroup.comap_map_eq, ker_generalLinearGroupMap_toZMod, sup_eq_left]

variable (H) in
/-- **The index at a finite level.** If `Γ(N) ≤ H`, the index of `H` in `GL ι ℤ̂` is the index of
its image in `GL ι (ZMod N)`. -/
theorem index_map_generalLinearGroupMap_toZMod {N : ℕ+}
    (h : (congruenceSubgroup.{u} ι N).toSubgroup ≤ H.toSubgroup) :
    (H.toSubgroup.map (GeneralLinearGroup.map (toZMod N))).index = H.toSubgroup.index :=
  H.toSubgroup.index_map_eq (generalLinearGroupMap_toZMod_surjective ι N)
    ((ker_generalLinearGroupMap_toZMod ι N).trans_le h)

/-- An open subgroup containing `Γ(N)` is the preimage of its image modulo `N`. -/
theorem openSubgroupOfZMod_map_eq_self {N : ℕ+}
    (h : (congruenceSubgroup.{u} ι N).toSubgroup ≤ H.toSubgroup) :
    openSubgroupOfZMod N (H.toSubgroup.map (GeneralLinearGroup.map (toZMod N))) = H :=
  OpenSubgroup.toSubgroup_injective (by
    rw [toSubgroup_openSubgroupOfZMod]
    exact (comap_map_generalLinearGroupMap_toZMod_eq_iff H N).mpr h)

/-- The preimage of a subgroup at level `N` has level dividing `N`. -/
theorem level_openSubgroupOfZMod_dvd (N : ℕ+) (K : Subgroup (GL ι (ZMod N))) :
    level (openSubgroupOfZMod.{u} N K) ∣ N :=
  (congruenceSubgroup_le_iff_level_dvd _ N).mp (congruenceSubgroup_le_openSubgroupOfZMod N K)

/-- **The level of `Γ(n)` is `n`** when `ι` has two distinct indices. For a single index the
level can be smaller: `Γ(2) = Γ(1)` in `GL₁(ℤ̂) = ℤ̂ˣ`. -/
@[simp]
theorem level_congruenceSubgroup [Nontrivial ι] (n : ℕ+) :
    level (congruenceSubgroup.{u} ι n).toOpenSubgroup = n :=
  PNat.eq <| Nat.dvd_antisymm
    (PNat.dvd_iff.mp ((congruenceSubgroup_le_iff_level_dvd _ n).mp le_rfl))
    (congruenceSubgroup_le_congruenceSubgroup_iff.mp (congruenceSubgroup_level_le _))

/-! ### The correspondence at a finite level -/

variable (ι)

/-- **The correspondence theorem at level `N`.** Reduction modulo `N` identifies the open
subgroups of `GL ι ℤ̂` containing `Γ(N)` with the subgroups of the finite group `GL ι (ZMod N)`;
the inverse takes the preimage. This is `MonoidHom.openSubgroupComapOrderIsoOfSurjective` for
reduction modulo `N`, whose kernel is `Γ(N)`. -/
noncomputable def openSubgroupOrderIso (N : ℕ+) :
    {H : OpenSubgroup (GL ι (Additive zHat.{u})) //
        (congruenceSubgroup.{u} ι N).toSubgroup ≤ H.toSubgroup} ≃o
      Subgroup (GL ι (ZMod N)) :=
  ((GeneralLinearGroup.map (toZMod N)).openSubgroupComapOrderIsoOfSurjective
    (generalLinearGroupMap_toZMod_surjective ι N) (ker_generalLinearGroupMap_toZMod ι N)
    (congruenceSubgroup ι N).toOpenSubgroup.isOpen).symm

variable {ι}

/-- The correspondence sends an open subgroup to its image modulo `N`. -/
@[simp]
theorem openSubgroupOrderIso_apply (N : ℕ+)
    (H : {H : OpenSubgroup (GL ι (Additive zHat.{u})) //
      (congruenceSubgroup.{u} ι N).toSubgroup ≤ H.toSubgroup}) :
    openSubgroupOrderIso ι N H = H.val.toSubgroup.map (GeneralLinearGroup.map (toZMod N)) := by
  rw [openSubgroupOrderIso, MonoidHom.openSubgroupComapOrderIsoOfSurjective_symm_apply]

/-- The inverse correspondence sends a subgroup of `GL ι (ZMod N)` to its preimage. -/
@[simp]
theorem coe_openSubgroupOrderIso_symm_apply (N : ℕ+) (K : Subgroup (GL ι (ZMod N))) :
    ((openSubgroupOrderIso.{u} ι N).symm K : OpenSubgroup (GL ι (Additive zHat.{u}))) =
      openSubgroupOfZMod N K :=
  OpenSubgroup.toSubgroup_injective <| by
    rw [openSubgroupOrderIso, OrderIso.symm_symm,
      MonoidHom.coe_openSubgroupComapOrderIsoOfSurjective_apply, toSubgroup_openSubgroupOfZMod]

end TauCeti.zHat
