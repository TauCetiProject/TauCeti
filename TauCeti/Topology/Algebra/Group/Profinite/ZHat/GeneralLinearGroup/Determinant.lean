/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.GeneralLinearGroup.Level
import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup

/-!
# The determinant of an open subgroup of `GL ι ℤ̂`

The determinant `det : GL ι ℤ̂ →* ℤ̂ˣ` is continuous and, for nonempty `ι`, surjective
(`Matrix.GeneralLinearGroup.continuous_det`, `Matrix.GeneralLinearGroup.det_surjective`), and it
commutes with the reductions modulo `n` (`Matrix.GeneralLinearGroup.map_det`). This file studies
the image `det H ≤ ℤ̂ˣ` of an open subgroup `H` of `GL ι ℤ̂`, for nonempty `ι`. Write `U(n)` for
the units congruent to `1` modulo `n`, the kernel of reduction `ℤ̂ˣ → (ZMod n)ˣ`.

* **The determinant of `Γ(n)` is `U(n)`:** a unit `a ≡ 1 mod n` is the determinant of the diagonal
  matrix `diag(a, 1, …, 1)`, which lies in the principal congruence subgroup `Γ(n)`. Reading
  `Γ(m) ⊔ Γ(n) = Γ(gcd m n)` in `GL₁(ℤ̂)` through the determinant gives
  `U(m) ⊔ U(n) = U(gcd m n)`.
* **The determinant image.** If `Γ(N) ≤ H`, then `U(N) ≤ det H`. So `det H` is open, it is the full
  preimage of its image in `(ZMod N)ˣ`, which is the determinant image of the reduction of `H` in
  `GL ι (ZMod N)`, and its index in `ℤ̂ˣ` is the index of that finite determinant image.
* **Full determinant.** `H` has **full determinant** (`TauCeti.zHat.IsFullDet`) when `det H = ℤ̂ˣ`,
  equivalently when `H` and `SL(ι, ℤ̂) = ker det` generate `GL ι ℤ̂`, equivalently when the
  reduction of `H` modulo any `N` with `Γ(N) ≤ H` has determinant image all of `(ZMod N)ˣ`. For
  `ι = Fin 2` these are the open subgroups `H ≤ GL₂(ℤ̂)` whose modular curves `X_H` are
  geometrically connected over `ℚ`.
* **The determinant level.** The **determinant level** of `H` (`TauCeti.zHat.detLevel`) is the
  least `M` with `U(M) ≤ det H`. The `M` with `U(M) ≤ det H` are exactly its multiples, it divides
  the level of `H`, and it is `1` exactly when `H` has full determinant.

The determinant image, full determinant and the determinant level are invariant under conjugation,
since `ℤ̂ˣ` is commutative. For the principal congruence subgroups: `Γ(n)` has full determinant
exactly when `n ≤ 2`, and its determinant level is `n`, except that `Γ(2m)` has determinant level
`m` for odd `m` (every unit of `ℤ̂` is odd), so the determinant level can be smaller than the
level.

## Main definitions

* `TauCeti.zHat.IsFullDet H`: the open subgroup `H` of `GL ι ℤ̂` has determinant image `ℤ̂ˣ`.
* `TauCeti.zHat.detLevel H`: the least `M : ℕ+` such that `det H` contains every unit congruent to
  `1` modulo `M`.

## Main results

* `TauCeti.zHat.map_det_congruenceSubgroup`: `det Γ(n) = U(n)`.
* `TauCeti.zHat.ker_unitsMap_toZMod_sup_ker_unitsMap_toZMod`: `U(m) ⊔ U(n) = U(gcd m n)`.
* `TauCeti.zHat.isOpen_map_det`: the determinant image of an open subgroup is open.
* `TauCeti.zHat.comap_map_unitsMap_toZMod_map_det`,
  `TauCeti.zHat.index_map_det_map_generalLinearGroupMap_toZMod`: if `Γ(N) ≤ H`, then `det H` is the
  preimage of the determinant image of the reduction of `H` modulo `N`, with the same index.
* `TauCeti.zHat.isFullDet_iff_map_det_map_generalLinearGroupMap_toZMod_eq_top`,
  `TauCeti.zHat.isFullDet_iff_sup_ker_det_eq_top`: full determinant at a finite level, and as
  `H ⊔ SL(ι, ℤ̂) = GL ι ℤ̂`.
* `TauCeti.zHat.ker_unitsMap_toZMod_le_map_det_iff_detLevel_dvd`: `U(M) ≤ det H` exactly when the
  determinant level divides `M`.
* `TauCeti.zHat.detLevel_dvd_level`, `TauCeti.zHat.detLevel_eq_one_iff`,
  `TauCeti.zHat.detLevel_comap_conj`: the determinant level divides the level, is `1` exactly for
  full determinant, and is invariant under conjugation.
* `TauCeti.zHat.isFullDet_congruenceSubgroup_iff`,
  `TauCeti.zHat.detLevel_congruenceSubgroup_of_mod_four_ne_two`,
  `TauCeti.zHat.detLevel_congruenceSubgroup_two_mul_of_odd`: the determinant of `Γ(n)`.

## References

* J. Rouse, A. V. Sutherland, D. Zureick-Brown, *ℓ-adic images of Galois for elliptic curves over
  ℚ*, Forum Math. Sigma 10 (2022), §2, where the open subgroups of `GL₂(ℤ̂)` with full
  determinant are those whose modular curves are geometrically connected over `ℚ`.
* D. Zywina, *On the possible images of the mod ℓ representations associated to elliptic curves
  over ℚ*, arXiv:1508.07660, §1.
-/

public section

open Matrix TauCeti TauCeti.zHat

universe u

namespace TauCeti.zHat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The determinant of the principal congruence subgroups -/

variable (ι) in
/-- **The determinant maps `Γ(n)` onto the units congruent to `1` modulo `n`.** A unit `a` with
`a ≡ 1 mod n` is the determinant of the diagonal matrix `diag(a, 1, …, 1)`, which lies in
`Γ(n)`. -/
@[simp]
theorem map_det_congruenceSubgroup [Nonempty ι] (n : ℕ+) :
    (congruenceSubgroup.{u} ι n).toSubgroup.map GeneralLinearGroup.det =
      (Units.map (toZMod.{u} n : Additive zHat.{u} →* ZMod n)).ker := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr fun g hg ↦ ?_) fun a ha ↦ ?_
  · rw [Subgroup.mem_comap, MonoidHom.mem_ker, ← GeneralLinearGroup.map_det,
      mem_congruenceSubgroup.mp hg, map_one]
  obtain ⟨i⟩ := ‹Nonempty ι›
  have ha' : toZMod n (a : Additive zHat.{u}) = 1 := by
    simpa using congrArg Units.val (MonoidHom.mem_ker.mp ha)
  refine ⟨GeneralLinearGroup.diagonal (Pi.mulSingle i a), mem_congruenceSubgroup.mpr ?_, ?_⟩
  · -- The diagonal entries reduce to `1`: the entry `a` because `a ≡ 1 mod n`.
    ext j k
    rcases eq_or_ne j k with rfl | hjk
    · rcases eq_or_ne j i with rfl | hj
      · simp [ha']
      · simp [hj]
    · simp [hjk]
  · refine Units.ext ?_
    rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.coe_diagonal_apply, det_diagonal,
      ← Units.coe_prod, Fintype.prod_pi_mulSingle']

/-- **`U(m) ⊔ U(n) = U(gcd m n)`:** a unit congruent to `1` modulo `gcd m n` is the product of a
unit congruent to `1` modulo `m` and one congruent to `1` modulo `n`. This is the determinant of
`Γ(m) ⊔ Γ(n) = Γ(gcd m n)` in `GL₁(ℤ̂)`. -/
theorem ker_unitsMap_toZMod_sup_ker_unitsMap_toZMod (m n : ℕ+) :
    (Units.map (toZMod.{u} m : Additive zHat.{u} →* ZMod m)).ker ⊔
        (Units.map (toZMod.{u} n : Additive zHat.{u} →* ZMod n)).ker =
      (Units.map (toZMod.{u} (m.gcd n) : Additive zHat.{u} →* ZMod (m.gcd n))).ker := by
  rw [← map_det_congruenceSubgroup.{u} (Fin 1), ← map_det_congruenceSubgroup.{u} (Fin 1),
    ← map_det_congruenceSubgroup.{u} (Fin 1), ← Subgroup.map_sup,
    ← OpenNormalSubgroup.toSubgroup_sup, congruenceSubgroup_sup_congruenceSubgroup]

/-! ### The determinant image of a subgroup -/

/-- The determinant commutes with reduction modulo `N`: the reduction of the determinant image of
`H` is the determinant image of the reduction of `H`. -/
theorem map_unitsMap_toZMod_map_det (H : Subgroup (GL ι (Additive zHat.{u}))) (N : ℕ+) :
    (H.map GeneralLinearGroup.det).map (Units.map (toZMod.{u} N : Additive zHat.{u} →* ZMod N)) =
      (H.map (GeneralLinearGroup.map (toZMod N))).map GeneralLinearGroup.det := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext g : 1
  exact (GeneralLinearGroup.map_det (toZMod N) g).symm

/-- **The determinant image is invariant under conjugation**, since `ℤ̂ˣ` is commutative: the
conjugate `g⁻¹ H g` has the same determinant image as `H`. -/
@[simp]
theorem map_det_comap_conj (H : OpenSubgroup (GL ι (Additive zHat.{u})))
    (g : GL ι (Additive zHat.{u})) :
    (H.comap (MulAut.conj g : GL ι (Additive zHat.{u}) →* GL ι (Additive zHat.{u}))
        (IsTopologicalGroup.continuous_conj g)).toSubgroup.map GeneralLinearGroup.det =
      H.toSubgroup.map GeneralLinearGroup.det := by
  -- `det (g x g⁻¹) = det x`, and `x ↦ g x g⁻¹` maps `g⁻¹ H g` onto `H`.
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := OpenSubgroup.mem_comap.mp (OpenSubgroup.mem_toSubgroup.mp hx)
    rw [MonoidHom.coe_ofClass, MulAut.conj_apply] at hx'
    exact ⟨g * x * g⁻¹, hx', by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨g⁻¹ * y * g, OpenSubgroup.mem_toSubgroup.mpr (OpenSubgroup.mem_comap.mpr ?_), ?_⟩
    · rw [MonoidHom.coe_ofClass, MulAut.conj_apply]
      simpa [mul_assoc] using hy
    · rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm]

section Nonempty

variable [Nonempty ι]

/-- A subgroup containing `Γ(N)` has determinant image containing every unit congruent to `1`
modulo `N`. -/
theorem ker_unitsMap_toZMod_le_map_det {H : Subgroup (GL ι (Additive zHat.{u}))} {N : ℕ+}
    (h : (congruenceSubgroup.{u} ι N).toSubgroup ≤ H) :
    (Units.map (toZMod.{u} N : Additive zHat.{u} →* ZMod N)).ker ≤
      H.map GeneralLinearGroup.det :=
  map_det_congruenceSubgroup ι N ▸ Subgroup.map_mono h

/-- **The determinant image is the preimage of its image modulo `N`.** If `Γ(N) ≤ H`, a unit lies
in `det H` exactly when its reduction modulo `N` lies in the determinant image of the reduction
of `H` modulo `N`. -/
theorem comap_map_unitsMap_toZMod_map_det {H : Subgroup (GL ι (Additive zHat.{u}))} {N : ℕ+}
    (h : (congruenceSubgroup.{u} ι N).toSubgroup ≤ H) :
    ((H.map (GeneralLinearGroup.map (toZMod N))).map GeneralLinearGroup.det).comap
        (Units.map (toZMod.{u} N : Additive zHat.{u} →* ZMod N)) =
      H.map GeneralLinearGroup.det := by
  rw [← map_unitsMap_toZMod_map_det, Subgroup.comap_map_eq, sup_eq_left]
  exact ker_unitsMap_toZMod_le_map_det h

/-- **The index of the determinant image at a finite level.** If `Γ(N) ≤ H`, the index of `det H`
in `ℤ̂ˣ` is the index in `(ZMod N)ˣ` of the determinant image of the reduction of `H`
modulo `N`. -/
theorem index_map_det_map_generalLinearGroupMap_toZMod {H : Subgroup (GL ι (Additive zHat.{u}))}
    {N : ℕ+} (h : (congruenceSubgroup.{u} ι N).toSubgroup ≤ H) :
    ((H.map (GeneralLinearGroup.map (toZMod N))).map GeneralLinearGroup.det).index =
      (H.map GeneralLinearGroup.det).index := by
  rw [← map_unitsMap_toZMod_map_det]
  exact Subgroup.index_map_eq _ (unitsMap_toZMod_surjective N) (ker_unitsMap_toZMod_le_map_det h)

/-- **The determinant image of an open subgroup is open**: it contains the open subgroup of the
units congruent to `1` modulo the level. -/
theorem isOpen_map_det (H : OpenSubgroup (GL ι (Additive zHat.{u}))) :
    IsOpen (H.toSubgroup.map GeneralLinearGroup.det : Set (Additive zHat.{u})ˣ) :=
  Subgroup.isOpen_mono (ker_unitsMap_toZMod_le_map_det (congruenceSubgroup_level_le H))
    (isOpen_ker_unitsMap_toZMod _)

/-- The determinant image of the preimage of a subgroup `K` of `GL ι (ZMod N)` is the preimage of
the determinant image of `K`. -/
@[simp]
theorem map_det_openSubgroupOfZMod (N : ℕ+) (K : Subgroup (GL ι (ZMod N))) :
    (openSubgroupOfZMod.{u} N K : Subgroup (GL ι (Additive zHat.{u}))).map
        GeneralLinearGroup.det =
      (K.map GeneralLinearGroup.det).comap
        (Units.map (toZMod.{u} N : Additive zHat.{u} →* ZMod N)) := by
  rw [← comap_map_unitsMap_toZMod_map_det (congruenceSubgroup_le_openSubgroupOfZMod N K),
    map_openSubgroupOfZMod]

end Nonempty

/-! ### Full determinant -/

/-- An open subgroup `H` of `GL ι ℤ̂` has **full determinant** when its determinant image is all
of `ℤ̂ˣ`. For `ι = Fin 2` these are the open subgroups of `GL₂(ℤ̂)` whose modular curves are
geometrically connected over `ℚ`. At any finite level `N` with `Γ(N) ≤ H` this can be read off
the reduction of `H` modulo `N`
(`TauCeti.zHat.isFullDet_iff_map_det_map_generalLinearGroupMap_toZMod_eq_top`). -/
def IsFullDet (H : OpenSubgroup (GL ι (Additive zHat.{u}))) : Prop :=
  H.toSubgroup.map GeneralLinearGroup.det = ⊤

/-- `H` has full determinant exactly when its determinant image is `⊤`. -/
theorem isFullDet_iff {H : OpenSubgroup (GL ι (Additive zHat.{u}))} :
    IsFullDet H ↔ H.toSubgroup.map GeneralLinearGroup.det = ⊤ :=
  Iff.rfl

/-- An open subgroup containing one with full determinant has full determinant. -/
theorem IsFullDet.mono {H K : OpenSubgroup (GL ι (Additive zHat.{u}))} (hH : IsFullDet H)
    (hHK : H ≤ K) : IsFullDet K :=
  top_le_iff.mp (hH ▸ Subgroup.map_mono (OpenSubgroup.toSubgroup_le.mpr hHK))

/-- **Full determinant is invariant under conjugation.** -/
@[simp]
theorem isFullDet_comap_conj_iff {H : OpenSubgroup (GL ι (Additive zHat.{u}))}
    {g : GL ι (Additive zHat.{u})} :
    IsFullDet (H.comap (MulAut.conj g : GL ι (Additive zHat.{u}) →* GL ι (Additive zHat.{u}))
      (IsTopologicalGroup.continuous_conj g)) ↔ IsFullDet H := by
  rw [isFullDet_iff, isFullDet_iff, map_det_comap_conj]

variable [Nonempty ι]

/-- The whole group has full determinant, since the determinant is surjective. -/
@[simp]
theorem isFullDet_top : IsFullDet (⊤ : OpenSubgroup (GL ι (Additive zHat.{u}))) := by
  rw [isFullDet_iff, OpenSubgroup.toSubgroup_top]
  exact Subgroup.map_top_of_surjective _ GeneralLinearGroup.det_surjective

/-- **Full determinant as `H ⊔ SL(ι, ℤ̂) = GL ι ℤ̂`:** `H` has full determinant exactly when `H`
and the kernel of the determinant generate `GL ι ℤ̂`. -/
theorem isFullDet_iff_sup_ker_det_eq_top {H : OpenSubgroup (GL ι (Additive zHat.{u}))} :
    IsFullDet H ↔
      H.toSubgroup ⊔ (GeneralLinearGroup.det : GL ι (Additive zHat.{u}) →* _).ker = ⊤ := by
  rw [isFullDet_iff, ← Subgroup.comap_map_eq, ← Subgroup.comap_top GeneralLinearGroup.det]
  exact (Subgroup.comap_injective GeneralLinearGroup.det_surjective).eq_iff.symm

/-- **Full determinant at a finite level.** If `Γ(N) ≤ H`, then `H` has full determinant exactly
when the reduction of `H` modulo `N` has determinant image all of `(ZMod N)ˣ`. -/
theorem isFullDet_iff_map_det_map_generalLinearGroupMap_toZMod_eq_top
    {H : OpenSubgroup (GL ι (Additive zHat.{u}))} {N : ℕ+}
    (h : (congruenceSubgroup.{u} ι N).toSubgroup ≤ H.toSubgroup) :
    IsFullDet H ↔
      (H.toSubgroup.map (GeneralLinearGroup.map (toZMod N))).map GeneralLinearGroup.det = ⊤ := by
  rw [isFullDet_iff, ← Subgroup.index_eq_one, ← index_map_det_map_generalLinearGroupMap_toZMod h,
    Subgroup.index_eq_one]

/-- The preimage of a subgroup `K` of `GL ι (ZMod N)` has full determinant exactly when the
determinant is surjective on `K`. -/
@[simp]
theorem isFullDet_openSubgroupOfZMod_iff {N : ℕ+} {K : Subgroup (GL ι (ZMod N))} :
    IsFullDet (openSubgroupOfZMod.{u} N K) ↔ K.map GeneralLinearGroup.det = ⊤ := by
  rw [isFullDet_iff_map_det_map_generalLinearGroupMap_toZMod_eq_top
    (congruenceSubgroup_le_openSubgroupOfZMod N K), map_openSubgroupOfZMod]

/-! ### The determinant level -/

/-- The determinant image of an open subgroup contains the units congruent to `1` modulo some
positive integer, for instance modulo the level. -/
theorem exists_ker_unitsMap_toZMod_le_map_det (H : OpenSubgroup (GL ι (Additive zHat.{u}))) :
    ∃ M : ℕ+, (Units.map (toZMod.{u} M : Additive zHat.{u} →* ZMod M)).ker ≤
      H.toSubgroup.map GeneralLinearGroup.det :=
  ⟨level H, ker_unitsMap_toZMod_le_map_det (congruenceSubgroup_level_le H)⟩

open scoped Classical in
/-- The **determinant level** of an open subgroup `H` of `GL ι ℤ̂`: the least positive integer `M`
such that every unit of `ℤ̂` congruent to `1` modulo `M` is the determinant of an element of `H`.
It plays for the open subgroup `det H` of `ℤ̂ˣ` the role the level plays for `H`: the `M` with
this property are exactly its multiples
(`TauCeti.zHat.ker_unitsMap_toZMod_le_map_det_iff_detLevel_dvd`). -/
noncomputable def detLevel (H : OpenSubgroup (GL ι (Additive zHat.{u}))) : ℕ+ :=
  PNat.find (exists_ker_unitsMap_toZMod_le_map_det H)

variable {H K : OpenSubgroup (GL ι (Additive zHat.{u}))}

variable (H) in
/-- The determinant image of `H` contains the units congruent to `1` modulo the determinant
level. -/
theorem ker_unitsMap_toZMod_detLevel_le :
    (Units.map (toZMod.{u} (detLevel H) : Additive zHat.{u} →* ZMod (detLevel H))).ker ≤
      H.toSubgroup.map GeneralLinearGroup.det := by
  classical
  exact PNat.find_spec (exists_ker_unitsMap_toZMod_le_map_det H)

/-- The determinant level is at most any `M` for which `det H` contains the units congruent to
`1` modulo `M`. -/
theorem detLevel_le_of_ker_unitsMap_toZMod_le {M : ℕ+}
    (h : (Units.map (toZMod.{u} M : Additive zHat.{u} →* ZMod M)).ker ≤
      H.toSubgroup.map GeneralLinearGroup.det) :
    detLevel H ≤ M := by
  classical
  exact PNat.find_min' (exists_ker_unitsMap_toZMod_le_map_det H) h

variable (H) in
/-- **The divisibility criterion for the determinant level.** The determinant image of `H`
contains the units congruent to `1` modulo `M` exactly when the determinant level of `H`
divides `M`. -/
theorem ker_unitsMap_toZMod_le_map_det_iff_detLevel_dvd (M : ℕ+) :
    (Units.map (toZMod.{u} M : Additive zHat.{u} →* ZMod M)).ker ≤
        H.toSubgroup.map GeneralLinearGroup.det ↔
      detLevel H ∣ M := by
  refine ⟨fun h ↦ ?_, fun h ↦
    (ker_unitsMap_toZMod_le_ker_unitsMap_toZMod (PNat.dvd_iff.mp h)).trans
      (ker_unitsMap_toZMod_detLevel_le H)⟩
  -- `det H` contains `U(detLevel H) ⊔ U(M) = U(gcd (detLevel H) M)`, so by minimality the
  -- determinant level is this gcd.
  have hgcd := ker_unitsMap_toZMod_sup_ker_unitsMap_toZMod.{u} (detLevel H) M ▸
    sup_le (ker_unitsMap_toZMod_detLevel_le H) h
  have heq : (detLevel H).gcd M = detLevel H :=
    le_antisymm (PNat.le_of_dvd (PNat.gcd_dvd_left _ _))
      (detLevel_le_of_ker_unitsMap_toZMod_le hgcd)
  exact heq ▸ PNat.gcd_dvd_right _ _

/-- If `Γ(N) ≤ H`, the determinant level of `H` divides `N`. -/
theorem detLevel_dvd_of_congruenceSubgroup_le {N : ℕ+}
    (h : (congruenceSubgroup.{u} ι N).toSubgroup ≤ H.toSubgroup) : detLevel H ∣ N :=
  (ker_unitsMap_toZMod_le_map_det_iff_detLevel_dvd H N).mp (ker_unitsMap_toZMod_le_map_det h)

variable (H) in
/-- **The determinant level divides the level.** -/
theorem detLevel_dvd_level : detLevel H ∣ level H :=
  detLevel_dvd_of_congruenceSubgroup_le (congruenceSubgroup_level_le H)

/-- A larger open subgroup has a determinant level dividing that of a smaller one. -/
theorem detLevel_dvd_detLevel_of_le (h : H ≤ K) : detLevel K ∣ detLevel H :=
  (ker_unitsMap_toZMod_le_map_det_iff_detLevel_dvd K _).mp
    ((ker_unitsMap_toZMod_detLevel_le H).trans
      (Subgroup.map_mono (OpenSubgroup.toSubgroup_le.mpr h)))

/-- **Determinant level one** is full determinant. -/
@[simp]
theorem detLevel_eq_one_iff : detLevel H = 1 ↔ IsFullDet H := by
  rw [← PNat.dvd_one_iff, ← ker_unitsMap_toZMod_le_map_det_iff_detLevel_dvd,
    ker_unitsMap_toZMod_one, top_le_iff, isFullDet_iff]

/-- The whole group has determinant level `1`. -/
@[simp]
theorem detLevel_top : detLevel (⊤ : OpenSubgroup (GL ι (Additive zHat.{u}))) = 1 :=
  detLevel_eq_one_iff.mpr isFullDet_top

/-- The preimage of a subgroup at level `N` has determinant level dividing `N`. -/
theorem detLevel_openSubgroupOfZMod_dvd (N : ℕ+) (K : Subgroup (GL ι (ZMod N))) :
    detLevel (openSubgroupOfZMod.{u} N K) ∣ N :=
  detLevel_dvd_of_congruenceSubgroup_le (congruenceSubgroup_le_openSubgroupOfZMod N K)

/-- **The determinant level is invariant under conjugation.** -/
@[simp]
theorem detLevel_comap_conj (H : OpenSubgroup (GL ι (Additive zHat.{u})))
    (g : GL ι (Additive zHat.{u})) :
    detLevel (H.comap (MulAut.conj g : GL ι (Additive zHat.{u}) →* GL ι (Additive zHat.{u}))
      (IsTopologicalGroup.continuous_conj g)) = detLevel H := by
  refine PNat.eq <| Nat.dvd_antisymm ?_ ?_ <;> rw [← PNat.dvd_iff]
  · rw [← ker_unitsMap_toZMod_le_map_det_iff_detLevel_dvd, map_det_comap_conj]
    exact ker_unitsMap_toZMod_detLevel_le H
  · rw [← ker_unitsMap_toZMod_le_map_det_iff_detLevel_dvd, ← map_det_comap_conj H g]
    exact ker_unitsMap_toZMod_detLevel_le _

/-! ### The principal congruence subgroups -/

variable (ι) in
/-- **`Γ(n)` has full determinant exactly when `n ≤ 2`**, that is, when `(ZMod n)ˣ` is
trivial. -/
theorem isFullDet_congruenceSubgroup_iff (n : ℕ+) :
    IsFullDet (congruenceSubgroup.{u} ι n).toOpenSubgroup ↔ (n : ℕ) ≤ 2 := by
  rw [isFullDet_iff, ← Subgroup.index_eq_one, map_det_congruenceSubgroup,
    index_ker_unitsMap_toZMod, Nat.totient_eq_one_iff]
  have := n.pos
  omega

variable (ι) in
/-- The determinant level `d` of `Γ(n)` divides `n` and has `φ(d) = φ(n)`. -/
private theorem detLevel_congruenceSubgroup_dvd_and_totient_eq (n : ℕ+) :
    (detLevel (congruenceSubgroup.{u} ι n).toOpenSubgroup : ℕ) ∣ n ∧
      (detLevel (congruenceSubgroup.{u} ι n).toOpenSubgroup : ℕ).totient = (n : ℕ).totient := by
  have hdn := PNat.dvd_iff.mp (detLevel_dvd_of_congruenceSubgroup_le
    (H := (congruenceSubgroup.{u} ι n).toOpenSubgroup) le_rfl)
  refine ⟨hdn, (ker_unitsMap_toZMod_le_ker_unitsMap_toZMod_iff_totient_eq hdn).mp ?_⟩
  rw [← map_det_congruenceSubgroup ι n]
  exact ker_unitsMap_toZMod_detLevel_le (congruenceSubgroup.{u} ι n).toOpenSubgroup

variable (ι) in
/-- **The determinant level of `Γ(n)` is `n` unless `n ≡ 2 mod 4`.** -/
theorem detLevel_congruenceSubgroup_of_mod_four_ne_two {n : ℕ+} (hn : (n : ℕ) % 4 ≠ 2) :
    detLevel (congruenceSubgroup.{u} ι n).toOpenSubgroup = n := by
  obtain ⟨hdn, hφ⟩ := detLevel_congruenceSubgroup_dvd_and_totient_eq.{u} ι n
  -- `φ(d) = φ(n)` with `d ∣ n` leaves `n = d` or `n = 2d`, and `n = 2d` forces `n ≡ 2 mod 4`.
  refine PNat.eq ((Nat.eq_or_eq_of_totient_eq_totient hdn hφ).resolve_right fun h ↦ hn ?_)
  have hd := (detLevel (congruenceSubgroup.{u} ι n).toOpenSubgroup).pos
  rcases Nat.even_or_odd (detLevel (congruenceSubgroup.{u} ι n).toOpenSubgroup : ℕ) with he | ho
  · have := Even.eq_of_totient_eq_totient hdn he hφ
    omega
  · obtain ⟨k, hk⟩ := ho
    omega

variable (ι) in
/-- **The determinant level of `Γ(2m)` is `m` for odd `m`.** Reduction `(ZMod 2m)ˣ → (ZMod m)ˣ`
is then an isomorphism, so every unit congruent to `1` modulo `m` is congruent to `1`
modulo `2m`. For `ι` with two indices `Γ(2m)` has level `2m`
(`TauCeti.zHat.level_congruenceSubgroup`), so the determinant level can be strictly smaller than
the level. -/
theorem detLevel_congruenceSubgroup_two_mul_of_odd {m : ℕ+} (hm : Odd (m : ℕ)) :
    detLevel (congruenceSubgroup.{u} ι (2 * m)).toOpenSubgroup = m := by
  obtain ⟨-, hφ⟩ := detLevel_congruenceSubgroup_dvd_and_totient_eq.{u} ι (2 * m)
  rw [PNat.mul_coe, PNat.val_ofNat, Nat.totient_two_mul_of_odd hm] at hφ
  -- `U(m) ≤ U(2m)`, so the determinant level `d` divides `m`; as `φ(d) = φ(m)` and `m` is odd, it
  -- is `m`.
  have hdm : detLevel (congruenceSubgroup.{u} ι (2 * m)).toOpenSubgroup ∣ m := by
    rw [← ker_unitsMap_toZMod_le_map_det_iff_detLevel_dvd, map_det_congruenceSubgroup,
      ker_unitsMap_toZMod_le_ker_unitsMap_toZMod_iff_totient_eq
        (by rw [PNat.mul_coe, PNat.val_ofNat]; exact dvd_mul_left _ _),
      PNat.mul_coe, PNat.val_ofNat, Nat.totient_two_mul_of_odd hm]
  refine PNat.eq ((Nat.eq_or_eq_of_totient_eq_totient (PNat.dvd_iff.mp hdm) hφ).resolve_right
    fun h ↦ ?_)
  obtain ⟨k, hk⟩ := hm
  omega

end TauCeti.zHat
