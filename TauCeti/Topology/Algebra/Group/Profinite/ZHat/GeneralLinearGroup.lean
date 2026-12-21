/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Units
import TauCeti.Data.ZMod.ChineseRemainder
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# The general linear groups over the profinite integers

For a finite type `ι`, the group `GL ι ℤ̂` of invertible matrices over the profinite integers
`ℤ̂ = Additive zHat` is the group of units of the compact, Hausdorff, totally disconnected ring
`Matrix ι ι ℤ̂`, with Mathlib's topology of units. Mathlib and Tau Ceti already supply its
topological group structure and its compactness, separation and total disconnectedness: they are
found by instance search and need no declaration here. This file studies its reductions modulo the
positive integers `n`, the homomorphisms `GeneralLinearGroup.map (zHat.toZMod n)` onto the finite
groups `GL ι (ZMod n)`, and shows that `GL ι ℤ̂` is their inverse limit, as a theorem about the
single carrier `GL ι ℤ̂` rather than a definition.

* The reductions are continuous and surjective, and compatible with the reductions
  `ZMod n → ZMod m` along divisibility. Surjectivity corrects the determinant: a unit of `ℤ̂`
  lifting the determinant of a matrix over `ZMod n` is realised as the determinant of an element of
  `GL ι ℤ̂`, and the quotient of determinant one lifts to `SL ι ℤ` by
  `Matrix.SpecialLinearGroup.map_intCast_zmod_surjective`.
* An element is determined by its reductions, a compatible family of elements of the groups
  `GL ι (ZMod n)` is the family of reductions of a unique element, and a map into `GL ι ℤ̂` is
  continuous as soon as all of its reductions are. All three are read off entrywise from the
  corresponding statements for `ℤ̂` itself (`zHat.ext_of_toZMod`,
  `zHat.existsUnique_forall_toZMod_eq`, `zHat.continuous_iff_forall_continuous_toZMod`).
* The kernels of the reductions are the principal congruence subgroups `Γ(n)`, open normal
  subgroups. They decrease along divisibility, `Γ(m) ⊓ Γ(n) = Γ(lcm m n)`, `Γ(1)` is everything,
  and they form a basis of neighbourhoods of the identity, so every open subgroup contains one.

For `ι = Fin 2` this is the carrier `GL₂(ℤ̂)` in which the adelic Galois representation of an
elliptic curve takes its values; the open subgroups containing some `Γ(n)` are exactly the open
subgroups, which is what makes the level of an open subgroup well defined. Taking `ι` general also
covers the similitude group `GSp₄(ℤ̂) ≤ GL (Fin 2 ⊕ Fin 2) ℤ̂` of genus-two Jacobians.

## Main definitions

* `TauCeti.zHat.congruenceSubgroup ι n`: the principal congruence subgroup `Γ(n)` of `GL ι ℤ̂`,
  the kernel of reduction modulo `n`, as an open normal subgroup.

## Main results

* `TauCeti.zHat.continuous_generalLinearGroupMap_toZMod`,
  `TauCeti.zHat.generalLinearGroupMap_toZMod_surjective`: the reductions are continuous and
  surjective.
* `TauCeti.zHat.generalLinearGroupMap_castHom_generalLinearGroupMap_toZMod`: they are compatible
  along divisibility.
* `TauCeti.zHat.ext_of_generalLinearGroupMap_toZMod`,
  `TauCeti.zHat.existsUnique_forall_generalLinearGroupMap_toZMod_eq`: `GL ι ℤ̂` is the inverse
  limit of the groups `GL ι (ZMod n)`; `TauCeti.zHat.existsUnique_forall_matrix_map_toZMod_eq` is
  the same statement for rectangular matrices.
* `TauCeti.zHat.continuous_iff_forall_continuous_generalLinearGroupMap_toZMod`: continuity into
  `GL ι ℤ̂` is detected by the reductions.
* `TauCeti.zHat.congruenceSubgroup_le_congruenceSubgroup`, `TauCeti.zHat.congruenceSubgroup_one`,
  `TauCeti.zHat.congruenceSubgroup_inf_congruenceSubgroup`: the lattice of congruence subgroups.
* `TauCeti.zHat.hasBasis_nhds_one_congruenceSubgroup`,
  `TauCeti.zHat.exists_congruenceSubgroup_le`: the congruence subgroups form a basis of
  neighbourhoods of `1`, and every open subgroup contains one of them.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Sections 1.1 and 2.1.
* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  Invent. Math. 15 (1972), §1, where `GL₂(ℤ̂)` is the target of the adelic representation.
-/

public section

namespace TauCeti

namespace zHat

universe u

open Matrix Filter Topology

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-! ### Rectangular matrices -/

/-- **Matrices over `ℤ̂` are the inverse limit of the matrices over the `ZMod n`.** A family of
matrices `x n` over `ZMod n`, compatible along the reductions `ZMod n → ZMod m` for `m ∣ n`, is
the family of entrywise reductions of a unique matrix over `ℤ̂`. -/
theorem existsUnique_forall_matrix_map_toZMod_eq {κ μ : Type*}
    (x : ∀ n : ℕ+, Matrix κ μ (ZMod n))
    (hx : ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), (x n).map (ZMod.castHom h (ZMod m)) = x m) :
    ∃! A : Matrix κ μ (Additive zHat.{u}), ∀ n : ℕ+, A.map (toZMod n) = x n := by
  -- Assemble each entry separately with `zHat.existsUnique_forall_toZMod_eq`.
  have h (i : κ) (j : μ) := existsUnique_forall_toZMod_eq.{u} (fun n ↦ x n i j)
    fun k n hkn ↦ congrFun (congrFun (hx k n hkn) i) j
  choose A hA hAu using h
  refine ⟨Matrix.of A, fun n ↦ Matrix.ext fun i j ↦ ?_, fun B hB ↦ Matrix.ext fun i j ↦
    hAu i j (B i j) fun n ↦ congrFun (congrFun (hB n) i) j⟩
  rw [Matrix.map_apply, Matrix.of_apply, hA i j n]

/-! ### The reductions -/

/-- **The reductions are continuous.** Reduction modulo `n` is continuous from `GL ι ℤ̂` to the
finite discrete group `GL ι (ZMod n)`. -/
theorem continuous_generalLinearGroupMap_toZMod (n : ℕ+) :
    Continuous (GeneralLinearGroup.map (n := ι) (toZMod.{u} n)) :=
  (continuous_toZMod n).generalLinearGroup_map

/-- **Compatibility of the reductions along divisibility.** Reducing modulo `n` and then modulo a
divisor `m` of `n` is reducing modulo `m`. -/
@[simp]
theorem generalLinearGroupMap_castHom_generalLinearGroupMap_toZMod {m n : ℕ+} (h : (m : ℕ) ∣ n)
    (g : GL ι (Additive zHat.{u})) :
    GeneralLinearGroup.map (ZMod.castHom h (ZMod m)) (GeneralLinearGroup.map (toZMod n) g) =
      GeneralLinearGroup.map (toZMod m) g := by
  ext i j
  simp only [GeneralLinearGroup.map_apply, ZMod.castHom_apply, cast_toZMod h]

/-- Compatibility of the reductions along divisibility, as an equality of homomorphisms. -/
theorem generalLinearGroupMap_castHom_comp_generalLinearGroupMap_toZMod {m n : ℕ+}
    (h : (m : ℕ) ∣ n) :
    (GeneralLinearGroup.map (n := ι) (ZMod.castHom h (ZMod m))).comp
        (GeneralLinearGroup.map (toZMod.{u} n)) =
      GeneralLinearGroup.map (toZMod m) :=
  MonoidHom.ext (generalLinearGroupMap_castHom_generalLinearGroupMap_toZMod ι h)

/-- **The reductions are surjective.** Every invertible matrix over `ZMod n` is the reduction of
an invertible matrix over `ℤ̂`. -/
theorem generalLinearGroupMap_toZMod_surjective (n : ℕ+) :
    Function.Surjective (GeneralLinearGroup.map (n := ι) (toZMod.{u} n)) := by
  -- The determinant of `g` lifts to a unit of `ℤ̂`, which is the determinant of some `D : GL ι ℤ̂`,
  -- and the quotient of `g` by the reduction of `D` has determinant one, so it lifts to `SL ι ℤ`.
  intro g
  cases isEmpty_or_nonempty ι
  · exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨u, hu⟩ := unitsMap_toZMod_surjective.{u} n (GeneralLinearGroup.det g)
  obtain ⟨D, rfl⟩ := GeneralLinearGroup.det_surjective (n := ι) u
  set r := GeneralLinearGroup.map (n := ι) (toZMod.{u} n)
  -- The quotient `g * (r D)⁻¹` has determinant one.
  have hdet : GeneralLinearGroup.det (g * (r D)⁻¹) = 1 := by
    rw [map_mul, map_inv, GeneralLinearGroup.map_det, ← hu]
    exact mul_inv_cancel _
  obtain ⟨γ, hγ⟩ := SpecialLinearGroup.map_intCast_zmod_surjective (n := ι) (d := n)
    (SpecialLinearGroup.toGLKerEquiv.symm ⟨_, hdet⟩)
  have hγ' : r (SpecialLinearGroup.mapGL (Additive zHat.{u}) γ) = g * (r D)⁻¹ := by
    ext i j
    simpa only [r, GeneralLinearGroup.map_apply, GeneralLinearGroup.val_map_apply, Units.val_mul,
      coe_units_inv, SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe,
      SpecialLinearGroup.toGLKerEquiv_symm_apply_coe, algebraMap_int_eq, Int.coe_castRingHom,
      Matrix.map_apply, map_intCast] using
      congrArg (fun A : SpecialLinearGroup ι (ZMod n) ↦ A i j) hγ
  exact ⟨SpecialLinearGroup.mapGL _ γ * D, by rw [map_mul, hγ', inv_mul_cancel_right]⟩

/-! ### The inverse-limit property -/

variable {ι}

/-- **An element of `GL ι ℤ̂` is determined by its reductions.** -/
theorem ext_of_generalLinearGroupMap_toZMod {g h : GL ι (Additive zHat.{u})}
    (H : ∀ n : ℕ+, GeneralLinearGroup.map (toZMod n) g = GeneralLinearGroup.map (toZMod n) h) :
    g = h :=
  Units.ext <| Matrix.ext fun i j ↦ ext_of_toZMod fun n ↦ by
    simpa only [GeneralLinearGroup.map_apply] using congrArg (fun A ↦ A i j) (H n)

/-- Two elements of `GL ι ℤ̂` are equal exactly when their reductions modulo every `n` agree. -/
theorem ext_iff_generalLinearGroupMap_toZMod {g h : GL ι (Additive zHat.{u})} :
    g = h ↔
      ∀ n : ℕ+, GeneralLinearGroup.map (toZMod n) g = GeneralLinearGroup.map (toZMod n) h :=
  ⟨fun H _ ↦ H ▸ rfl, ext_of_generalLinearGroupMap_toZMod⟩

/-- **`GL ι ℤ̂` is the inverse limit of the groups `GL ι (ZMod n)`.** A family of invertible
matrices over the `ZMod n`, compatible along the reductions `ZMod n → ZMod m` for `m ∣ n`, is the
family of reductions of a unique element of `GL ι ℤ̂`. -/
theorem existsUnique_forall_generalLinearGroupMap_toZMod_eq (x : ∀ n : ℕ+, GL ι (ZMod n))
    (hx : ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), GeneralLinearGroup.map (ZMod.castHom h (ZMod m)) (x n) =
      x m) :
    ∃! g : GL ι (Additive zHat.{u}), ∀ n : ℕ+, GeneralLinearGroup.map (toZMod n) g = x n := by
  obtain ⟨A, hA, -⟩ := existsUnique_forall_matrix_map_toZMod_eq.{u} (fun n ↦ (x n : Matrix ι ι _))
    fun m n h ↦ Matrix.ext fun i j ↦ by
      simpa only [GeneralLinearGroup.map_apply, Matrix.map_apply] using
        congrArg (fun g ↦ g i j) (hx m n h)
  obtain ⟨B, hB, -⟩ := existsUnique_forall_matrix_map_toZMod_eq.{u}
    (fun n ↦ ((x n)⁻¹ : GL ι (ZMod n)).val)
    fun m n h ↦ Matrix.ext fun i j ↦ by
      simpa only [← map_inv, GeneralLinearGroup.map_apply, Matrix.map_apply] using
        congrArg (fun g ↦ (g⁻¹ : GL ι (ZMod m)) i j) (hx m n h)
  -- A product of matrices over `ℤ̂` is determined by the products of its reductions.
  have hmul {P Q R : Matrix ι ι (Additive zHat.{u})}
      (h : ∀ n : ℕ+, P.map (toZMod n) * Q.map (toZMod n) = R.map (toZMod n)) : P * Q = R :=
    Matrix.ext fun i j ↦ ext_of_toZMod fun n ↦ by
      have hn := congrFun (congrFun (h n) i) j
      rw [← Matrix.map_mul, Matrix.map_apply, Matrix.map_apply] at hn
      exact hn
  have hAB : A * B = 1 := hmul fun n ↦ by simp [hA, hB]
  have hBA : B * A = 1 := hmul fun n ↦ by simp [hA, hB]
  have hg (n : ℕ+) : GeneralLinearGroup.map (toZMod n) ⟨A, B, hAB, hBA⟩ = x n :=
    Units.ext <| Matrix.ext fun i j ↦ by
      simpa only [GeneralLinearGroup.map_apply, Units.val_mk, Matrix.map_apply] using
        congrFun (congrFun (hA n) i) j
  exact ⟨_, hg, fun g' hg' ↦ ext_of_generalLinearGroupMap_toZMod fun n ↦ by rw [hg', hg]⟩

/-- **Continuity into `GL ι ℤ̂` is detected by the reductions.** A map into `GL ι ℤ̂` is continuous
exactly when all of its reductions modulo `n` are. -/
theorem continuous_iff_forall_continuous_generalLinearGroupMap_toZMod {X : Type*}
    [TopologicalSpace X] {f : X → GL ι (Additive zHat.{u})} :
    Continuous f ↔
      ∀ n : ℕ+, Continuous fun x ↦ GeneralLinearGroup.map (toZMod n) (f x) := by
  refine ⟨fun hf n ↦ (continuous_generalLinearGroupMap_toZMod ι n).comp hf, fun h ↦ ?_⟩
  -- The entries of `f` and of its inverse are continuous because their reductions are entries
  -- of the continuous reductions of `f` and of their inverses.
  have hentry {F : X → GL ι (Additive zHat.{u})}
      (hF : ∀ n : ℕ+, Continuous fun x ↦ GeneralLinearGroup.map (toZMod n) (F x)) :
      Continuous fun x ↦ (F x : Matrix ι ι (Additive zHat.{u})) :=
    continuous_matrix fun i j ↦ continuous_iff_forall_continuous_toZMod.mpr fun n ↦
      ((Units.continuous_val.comp (hF n)).matrix_elem i j).congr fun x ↦
        GeneralLinearGroup.map_apply _ i j (F x)
  refine Units.continuous_iff.mpr ⟨hentry h, ?_⟩
  simpa only [Units.inv_eq_val_inv] using
    hentry (F := fun x ↦ (f x)⁻¹) fun n ↦
      (h n).inv.congr fun x ↦ (map_inv (GeneralLinearGroup.map (toZMod n)) (f x)).symm

/-! ### The principal congruence subgroups -/

variable (ι)

/-- The **principal congruence subgroup** `Γ(n)` of `GL ι ℤ̂`: the kernel of reduction modulo
`n`, an open normal subgroup, since `GL ι (ZMod n)` is discrete. The `Γ(n)` form a basis of
neighbourhoods of the identity (`zHat.hasBasis_nhds_one_congruenceSubgroup`). -/
noncomputable def congruenceSubgroup (n : ℕ+) : OpenNormalSubgroup (GL ι (Additive zHat.{u})) where
  toSubgroup := (GeneralLinearGroup.map (toZMod.{u} n)).ker
  isOpen' := (isOpen_discrete {1}).preimage (continuous_generalLinearGroupMap_toZMod ι n)
  isNormal' := MonoidHom.normal_ker _

/-- The principal congruence subgroup `Γ(n)` is the kernel of reduction modulo `n`. -/
theorem ker_generalLinearGroupMap_toZMod (n : ℕ+) :
    (GeneralLinearGroup.map (n := ι) (toZMod.{u} n)).ker =
      (congruenceSubgroup.{u} ι n).toSubgroup :=
  (rfl)

variable {ι} in
/-- An element lies in `Γ(n)` exactly when it reduces to the identity modulo `n`. -/
@[simp]
theorem mem_congruenceSubgroup {n : ℕ+} {g : GL ι (Additive zHat.{u})} :
    g ∈ congruenceSubgroup ι n ↔ GeneralLinearGroup.map (toZMod n) g = 1 :=
  MonoidHom.mem_ker

/-- `Γ(1)` is the whole group: every matrix over `ZMod 1` is the identity. -/
@[simp]
theorem congruenceSubgroup_one : congruenceSubgroup.{u} ι 1 = ⊤ := by
  have : Subsingleton (ZMod ((1 : ℕ+) : ℕ)) := ZMod.subsingleton_iff.mpr rfl
  ext g
  exact iff_of_true (mem_congruenceSubgroup.mpr (Subsingleton.elim _ _)) trivial

/-- **The congruence subgroups decrease along divisibility:** `Γ(n) ≤ Γ(m)` when `m ∣ n`. -/
theorem congruenceSubgroup_le_congruenceSubgroup {m n : ℕ+} (h : (m : ℕ) ∣ n) :
    congruenceSubgroup.{u} ι n ≤ congruenceSubgroup ι m := fun g hg ↦ by
  rw [mem_congruenceSubgroup] at hg ⊢
  rw [← generalLinearGroupMap_castHom_generalLinearGroupMap_toZMod ι h, hg, map_one]

/-- **`Γ(m) ⊓ Γ(n) = Γ(lcm m n)`:** an element is the identity modulo `lcm m n` exactly when it is
the identity modulo `m` and modulo `n`. -/
theorem congruenceSubgroup_inf_congruenceSubgroup (m n : ℕ+) :
    congruenceSubgroup.{u} ι m ⊓ congruenceSubgroup ι n = congruenceSubgroup ι (m.lcm n) := by
  have hml : (m : ℕ) ∣ m.lcm n := by rw [PNat.lcm_coe]; exact Nat.dvd_lcm_left _ _
  have hnl : (n : ℕ) ∣ m.lcm n := by rw [PNat.lcm_coe]; exact Nat.dvd_lcm_right _ _
  refine le_antisymm (fun g hg ↦ ?_) (le_inf (congruenceSubgroup_le_congruenceSubgroup ι hml)
    (congruenceSubgroup_le_congruenceSubgroup ι hnl))
  -- An entry of the reduction modulo `lcm m n` agrees with the entry of `1` modulo any divisor
  -- `k` modulo which `g` reduces to `1`.
  have hred {k : ℕ+} (hk : (k : ℕ) ∣ m.lcm n) (hgk : GeneralLinearGroup.map (toZMod k) g = 1)
      (i j : ι) :
      ZMod.castHom hk (ZMod k) (GeneralLinearGroup.map (toZMod (m.lcm n)) g i j) =
        ZMod.castHom hk (ZMod k) ((1 : GL ι (ZMod (m.lcm n))) i j) := by
    rw [← GeneralLinearGroup.map_apply, ← GeneralLinearGroup.map_apply,
      generalLinearGroupMap_castHom_generalLinearGroupMap_toZMod ι hk, hgk, map_one]
  refine mem_congruenceSubgroup.mpr <| Units.ext <| Matrix.ext fun i j ↦
    ZMod.eq_of_castHom_eq_of_castHom_eq hml hnl (PNat.lcm_coe m n).dvd
      (hred hml (mem_congruenceSubgroup.mp hg.1) i j)
      (hred hnl (mem_congruenceSubgroup.mp hg.2) i j)

/-- The principal congruence subgroups meet in the identity alone: an element reducing to the
identity modulo every `n` is the identity. -/
theorem iInter_congruenceSubgroup :
    ⋂ n : ℕ+, (congruenceSubgroup.{u} ι n : Set (GL ι (Additive zHat.{u}))) = {1} := by
  ext g
  simp only [Set.mem_iInter, SetLike.mem_coe, mem_congruenceSubgroup, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ext_of_generalLinearGroupMap_toZMod fun n ↦ by rw [h, map_one], ?_⟩
  rintro rfl n
  exact map_one _

/-- **The principal congruence subgroups form a basis of neighbourhoods of the identity.** -/
theorem hasBasis_nhds_one_congruenceSubgroup :
    (𝓝 (1 : GL ι (Additive zHat.{u}))).HasBasis (fun _ ↦ True)
      fun n : ℕ+ ↦ (congruenceSubgroup ι n : Set (GL ι (Additive zHat.{u}))) := by
  refine ⟨fun s ↦ ⟨fun hs ↦ ?_, fun ⟨n, _, hn⟩ ↦
    Filter.mem_of_superset ((congruenceSubgroup ι n).isOpen.mem_nhds (one_mem _)) hn⟩⟩
  -- The `Γ(n)` are closed in the compact group `GL ι ℤ̂`, directed along divisibility, and meet in
  -- `{1}`, so every neighbourhood of `1` contains one of them.
  have hdir : Directed (· ⊇ ·) fun n : ℕ+ ↦
      (congruenceSubgroup.{u} ι n : Set (GL ι (Additive zHat.{u}))) := fun m n ↦
    ⟨m * n, congruenceSubgroup_le_congruenceSubgroup ι (PNat.mul_coe m n ▸ dvd_mul_right _ _),
      congruenceSubgroup_le_congruenceSubgroup ι (PNat.mul_coe m n ▸ dvd_mul_left _ _)⟩
  have hclosed (n : ℕ+) :
      IsClosed (congruenceSubgroup.{u} ι n : Set (GL ι (Additive zHat.{u}))) :=
    OpenSubgroup.isClosed (congruenceSubgroup ι n).toOpenSubgroup
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' hdir (fun n ↦ (hclosed n).isCompact) hclosed
    (by rwa [iInter_congruenceSubgroup, nhdsSet_singleton])
  exact ⟨n, trivial, hn⟩

/-- **Every open subgroup of `GL ι ℤ̂` contains a principal congruence subgroup.** -/
theorem exists_congruenceSubgroup_le (H : OpenSubgroup (GL ι (Additive zHat.{u}))) :
    ∃ n : ℕ+, (congruenceSubgroup ι n).toSubgroup ≤ H.toSubgroup := by
  obtain ⟨n, -, hn⟩ := (hasBasis_nhds_one_congruenceSubgroup.{u} ι).mem_iff.mp
    (H.isOpen.mem_nhds (one_mem H))
  exact ⟨n, hn⟩

end zHat

end TauCeti
