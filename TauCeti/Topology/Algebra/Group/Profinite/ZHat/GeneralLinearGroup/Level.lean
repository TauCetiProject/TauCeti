/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Find
public import Mathlib.GroupTheory.Index
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.GeneralLinearGroup.Basic

/-!
# The level of an open subgroup of `GL ι ℤ̂`

Every open subgroup `H` of `GL ι ℤ̂` contains a principal congruence subgroup `Γ(N)`
(`TauCeti.zHat.exists_congruenceSubgroup_le`), and its **level** is the least positive `N` for
which it does. Because `Γ(m) ⊔ Γ(n) = Γ(gcd m n)`, the positive `N` with `Γ(N) ≤ H` are exactly
the multiples of the level. For any such `N`, `H` is the full preimage of its image in the finite
group `GL ι (ZMod N)`, has the same index as that image, and the open subgroups containing `Γ(N)`
correspond exactly to the subgroups of `GL ι (ZMod N)`. So every question about an open subgroup
of `GL₂(ℤ̂)` (its index, its conjugates, its intersections) can be read off a finite group at a
multiple of its level, and the level itself is the smallest such modulus.

## Main definitions

* `OpenSubgroup.level H`: the least `N : ℕ+` with `Γ(N) ≤ H`.
* `TauCeti.zHat.openSubgroupOfZMod N K`: the preimage in `GL ι ℤ̂` of a subgroup `K` of
  `GL ι (ZMod N)`, an open subgroup containing `Γ(N)`.
* `TauCeti.zHat.openSubgroupOrderIso N`: the correspondence between open subgroups of `GL ι ℤ̂`
  containing `Γ(N)` and subgroups of `GL ι (ZMod N)`.

## Main results

* `OpenSubgroup.congruenceSubgroup_le_iff_level_dvd`: `Γ(N) ≤ H` exactly when the level of `H`
  divides `N`.
* `OpenSubgroup.level_eq_one_iff`: the level is `1` exactly for the whole group.
* `OpenSubgroup.level_inf`: the level of `H ⊓ K` is the least common multiple of the levels.
* `OpenSubgroup.level_comap_conj`: the level is invariant under conjugation.
* `OpenSubgroup.level_congruenceSubgroup`: when `ι` has two indices, `Γ(n)` has level `n`.
* `OpenSubgroup.comap_map_generalLinearGroupMap_toZMod_eq_iff`,
  `OpenSubgroup.index_map_generalLinearGroupMap_toZMod`: `Γ(N) ≤ H` exactly when `H` is the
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

end TauCeti.zHat

/-! ### The level -/

namespace OpenSubgroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Classical in
/-- The **level** of an open subgroup `H` of `GL ι ℤ̂`: the least positive integer `N` such that
`H` contains the principal congruence subgroup `Γ(N)`, which exists by
`TauCeti.zHat.exists_congruenceSubgroup_le`. The `N` with `Γ(N) ≤ H` are exactly the multiples of
the level (`OpenSubgroup.congruenceSubgroup_le_iff_level_dvd`). -/
noncomputable def level (H : OpenSubgroup (GL ι (Additive zHat.{u}))) : ℕ+ :=
  PNat.find (exists_congruenceSubgroup_le ι H)

variable {H K : OpenSubgroup (GL ι (Additive zHat.{u}))}

variable (H) in
/-- An open subgroup contains the principal congruence subgroup of its level. -/
theorem congruenceSubgroup_level_le :
    (congruenceSubgroup.{u} ι H.level).toSubgroup ≤ H.toSubgroup := by
  classical
  exact PNat.find_spec (exists_congruenceSubgroup_le ι H)

/-- The level is at most any `N` with `Γ(N) ≤ H`. -/
theorem level_le_of_congruenceSubgroup_le {N : ℕ+}
    (h : (congruenceSubgroup.{u} ι N).toSubgroup ≤ H.toSubgroup) : H.level ≤ N := by
  classical
  exact PNat.find_min' (exists_congruenceSubgroup_le ι H) h

variable (H) in
/-- **The divisibility criterion.** An open subgroup `H` contains `Γ(N)` exactly when its level
divides `N`. If `Γ(N) ≤ H`, then `H` also contains `Γ(level H) ⊔ Γ(N) = Γ(gcd (level H) N)`, so
by minimality the level equals this gcd and divides `N`. -/
theorem congruenceSubgroup_le_iff_level_dvd (N : ℕ+) :
    (congruenceSubgroup.{u} ι N).toSubgroup ≤ H.toSubgroup ↔ H.level ∣ N := by
  refine ⟨fun h ↦ ?_, fun h g hg ↦ congruenceSubgroup_level_le H
    (congruenceSubgroup_le_congruenceSubgroup ι (PNat.dvd_iff.mp h) hg)⟩
  have hgcd : (congruenceSubgroup.{u} ι (H.level.gcd N)).toSubgroup ≤ H.toSubgroup := by
    rw [← congruenceSubgroup_sup_congruenceSubgroup]
    exact sup_le (congruenceSubgroup_level_le H) h
  have heq : H.level.gcd N = H.level :=
    le_antisymm (PNat.le_of_dvd (PNat.gcd_dvd_left _ _)) (level_le_of_congruenceSubgroup_le hgcd)
  exact heq ▸ PNat.gcd_dvd_right _ _

/-- Two open subgroups containing the same principal congruence subgroups have the same level. -/
theorem level_eq_of_forall_congruenceSubgroup_le_iff
    (h : ∀ N : ℕ+, (congruenceSubgroup.{u} ι N).toSubgroup ≤ H.toSubgroup ↔
      (congruenceSubgroup.{u} ι N).toSubgroup ≤ K.toSubgroup) :
    H.level = K.level :=
  PNat.eq <| Nat.dvd_antisymm
    (PNat.dvd_iff.mp ((congruenceSubgroup_le_iff_level_dvd H _).mp
      ((h _).mpr (congruenceSubgroup_level_le K))))
    (PNat.dvd_iff.mp ((congruenceSubgroup_le_iff_level_dvd K _).mp
      ((h _).mp (congruenceSubgroup_level_le H))))

/-- A larger open subgroup has a level dividing the level of a smaller one. -/
theorem level_dvd_level_of_le (h : H ≤ K) : K.level ∣ H.level :=
  (congruenceSubgroup_le_iff_level_dvd K _).mp
    ((congruenceSubgroup_level_le H).trans (OpenSubgroup.toSubgroup_le.mpr h))

/-- **The level of an intersection** is the least common multiple of the levels: `Γ(N)` lies in
`H ⊓ K` exactly when it lies in both, that is, when both levels divide `N`. -/
theorem level_inf (H K : OpenSubgroup (GL ι (Additive zHat.{u}))) :
    (H ⊓ K).level = H.level.lcm K.level := by
  refine PNat.eq <| Nat.dvd_antisymm ?_ ?_
  · rw [← PNat.dvd_iff, ← congruenceSubgroup_le_iff_level_dvd, OpenSubgroup.toSubgroup_inf,
      ← congruenceSubgroup_inf_congruenceSubgroup]
    exact inf_le_inf (congruenceSubgroup_level_le H) (congruenceSubgroup_level_le K)
  · rw [PNat.lcm_coe]
    exact Nat.lcm_dvd (PNat.dvd_iff.mp (level_dvd_level_of_le inf_le_left))
      (PNat.dvd_iff.mp (level_dvd_level_of_le inf_le_right))

/-- **Level one** is the whole group: `Γ(1) = GL ι ℤ̂`. -/
@[simp]
theorem level_eq_one_iff : H.level = 1 ↔ H = ⊤ := by
  rw [← PNat.dvd_one_iff, ← congruenceSubgroup_le_iff_level_dvd, congruenceSubgroup_one,
    ← OpenSubgroup.toSubgroup_eq_top]
  exact top_le_iff

/-- The whole group has level `1`. -/
@[simp]
theorem level_top : (⊤ : OpenSubgroup (GL ι (Additive zHat.{u}))).level = 1 :=
  level_eq_one_iff.mpr rfl

/-- **The level is invariant under conjugation:** `H` and `g⁻¹ H g` contain the same principal
congruence subgroups, since these are normal. -/
theorem level_comap_conj (H : OpenSubgroup (GL ι (Additive zHat.{u})))
    (g : GL ι (Additive zHat.{u})) :
    (H.comap (MulAut.conj g).toMonoidHom (IsTopologicalGroup.continuous_conj g)).level =
      H.level := by
  refine level_eq_of_forall_congruenceSubgroup_le_iff fun N ↦ ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · -- `x = g (g⁻¹ x g) g⁻¹` with `g⁻¹ x g ∈ Γ(N)`.
    have hx' : g⁻¹ * x * g⁻¹⁻¹ ∈ (congruenceSubgroup ι N).toSubgroup :=
      (congruenceSubgroup ι N).isNormal'.conj_mem x hx g⁻¹
    have := h hx'
    simpa [OpenSubgroup.mem_comap, mul_assoc] using this
  · exact h ((congruenceSubgroup ι N).isNormal'.conj_mem x hx g)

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
  OpenSubgroup.toSubgroup_injective ((comap_map_generalLinearGroupMap_toZMod_eq_iff H N).mpr h)

/-- The preimage of a subgroup at level `N` has level dividing `N`. -/
theorem level_openSubgroupOfZMod_dvd (N : ℕ+) (K : Subgroup (GL ι (ZMod N))) :
    (openSubgroupOfZMod.{u} N K).level ∣ N :=
  (congruenceSubgroup_le_iff_level_dvd _ N).mp (congruenceSubgroup_le_openSubgroupOfZMod N K)

/-- **The level of `Γ(n)` is `n`** when `ι` has two distinct indices. For a single index the
level can be smaller: `Γ(2) = Γ(1)` in `GL₁(ℤ̂) = ℤ̂ˣ`. -/
@[simp]
theorem level_congruenceSubgroup [Nontrivial ι] (n : ℕ+) :
    (congruenceSubgroup.{u} ι n).toOpenSubgroup.level = n :=
  PNat.eq <| Nat.dvd_antisymm
    (PNat.dvd_iff.mp ((congruenceSubgroup_le_iff_level_dvd _ n).mp le_rfl))
    (congruenceSubgroup_le_congruenceSubgroup_iff.mp (congruenceSubgroup_level_le _))

end OpenSubgroup

/-! ### The correspondence at a finite level -/

namespace TauCeti.zHat

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- **The correspondence theorem at level `N`.** Reduction modulo `N` identifies the open
subgroups of `GL ι ℤ̂` containing `Γ(N)` with the subgroups of the finite group `GL ι (ZMod N)`;
the inverse takes the preimage. -/
noncomputable def openSubgroupOrderIso (N : ℕ+) :
    {H : OpenSubgroup (GL ι (Additive zHat.{u})) //
        (congruenceSubgroup.{u} ι N).toSubgroup ≤ H.toSubgroup} ≃o
      Subgroup (GL ι (ZMod N)) where
  toFun H := H.val.toSubgroup.map (GeneralLinearGroup.map (toZMod N))
  invFun K := ⟨openSubgroupOfZMod N K, congruenceSubgroup_le_openSubgroupOfZMod N K⟩
  left_inv H := Subtype.ext (OpenSubgroup.openSubgroupOfZMod_map_eq_self H.property)
  right_inv K := map_openSubgroupOfZMod N K
  map_rel_iff' {H K} := by
    dsimp only [Equiv.coe_fn_mk]
    conv_rhs => rw [← Subtype.coe_le_coe, ← OpenSubgroup.openSubgroupOfZMod_map_eq_self H.property,
      ← OpenSubgroup.openSubgroupOfZMod_map_eq_self K.property,
      openSubgroupOfZMod_le_openSubgroupOfZMod_iff]

variable {ι}

/-- The correspondence sends an open subgroup to its image modulo `N`. -/
@[simp]
theorem openSubgroupOrderIso_apply (N : ℕ+)
    (H : {H : OpenSubgroup (GL ι (Additive zHat.{u})) //
      (congruenceSubgroup.{u} ι N).toSubgroup ≤ H.toSubgroup}) :
    openSubgroupOrderIso ι N H = H.val.toSubgroup.map (GeneralLinearGroup.map (toZMod N)) :=
  (rfl)

/-- The inverse correspondence sends a subgroup of `GL ι (ZMod N)` to its preimage. -/
@[simp]
theorem coe_openSubgroupOrderIso_symm_apply (N : ℕ+) (K : Subgroup (GL ι (ZMod N))) :
    ((openSubgroupOrderIso.{u} ι N).symm K : OpenSubgroup (GL ι (Additive zHat.{u}))) =
      openSubgroupOfZMod N K :=
  (rfl)

end TauCeti.zHat
