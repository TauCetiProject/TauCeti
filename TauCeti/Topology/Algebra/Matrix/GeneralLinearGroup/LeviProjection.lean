/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.LeviProjection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.LinearAlgebra.Matrix.Block.DiagonalPart.Triangular
import TauCeti.Order.Compare
import TauCeti.Topology.Algebra.Group.Subgroup.LocallyCompact
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Continuity of the projection of a parabolic subgroup of `GL m R` onto its Levi subgroup

For a topological ring `R` and a ranking `b` of the finite index type `m`, the projection
`TauCeti.leviProjection b R` of the block upper triangular subgroup of `GL m R` onto the block
diagonal subgroup is continuous. It is an open quotient map, because the inclusion of the Levi
subgroup is a continuous section.

## Main definitions

* `TauCeti.continuousLeviProjection b R`: the Levi projection, as a continuous homomorphism.
* `TauCeti.leviProjectionRestrict R h`: for a ranking `b'` finer than `b`, the Levi projection of
  `b` from the parabolic subgroup of `b'` to the parabolic subgroup it defines in the Levi subgroup
  of `b`.
* `TauCeti.leviSubgroupLeviProjection R b' b`: the projection from the parabolic subgroup that `b'`
  defines in the Levi subgroup of `b` onto the Levi subgroup of `b'`.
* `TauCeti.leviSubgroupLeviInclusion R h`: the inclusion of the Levi subgroup of `b'` into that
  parabolic subgroup.

## Main results

* `TauCeti.isOpenQuotientMap_continuousLeviProjection`: the projection is an open quotient map.
* `TauCeti.leviSubgroupLeviProjection_leviSubgroupLeviInclusion`,
  `TauCeti.ker_leviSubgroupLeviProjection`: the inclusion of the Levi subgroup of `b'` is a section
  of the projection onto it, and the kernel is the block upper unitriangular subgroup.
* `TauCeti.locallyCompactSpace_unitriangularSubgroup_subgroupOf_leviSubgroup`: over a locally
  compact Hausdorff ring, the unitriangular subgroup of a Levi subgroup is locally compact.
* `TauCeti.leviSubgroupLeviProjection_leviProjectionRestrict`: the two projections for a finer
  ranking `b'` compose to the Levi projection of `b'`.
* `TauCeti.isSmoothCharacter_leviSubgroup_fin_two_iff`: a character `diag(a, d) ↦ χ₁(a) χ₂(d)` of the
  diagonal matrices in `GL₂` is smooth exactly when `χ₁` and `χ₂` are.
-/

public section

open Matrix Topology

namespace TauCeti

variable {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] {b : m → α}
  {R : Type*} [CommRing R] [TopologicalSpace R]

variable (b R) in
/-- **The projection of a standard parabolic subgroup of `GL m R` onto its Levi subgroup**, as a
continuous homomorphism. -/
def continuousLeviProjection : blockTriangularGroup R b →ₜ* leviSubgroup b R where
  toMonoidHom := leviProjection b R
  continuous_toFun := by
    have h : Continuous fun p : blockTriangularGroup R b ↦
        (p : GL m R).val.blockDiagonalPart b := by
      refine continuous_matrix fun i j ↦ ?_
      simp only [blockDiagonalPart_apply]
      split_ifs
      · exact (Units.continuous_val.comp continuous_subtypeVal).matrix_elem i j
      · exact continuous_const
    have hv (p : blockTriangularGroup R b) :
        (leviProjection b R p : GL m R).val = (p : GL m R).val.blockDiagonalPart b :=
      coe_leviProjection p
    have hi : Continuous fun p : blockTriangularGroup R b ↦ p⁻¹ :=
      continuous_induced_rng.2 (continuous_inv.comp continuous_subtypeVal)
    -- The inverse of the projection of `p` is the projection of `p⁻¹`.
    have h' : Continuous fun p : blockTriangularGroup R b ↦
        ((leviProjection b R p : GL m R)⁻¹).val := by
      simpa only [Function.comp_def, ← hv, map_inv, Subgroup.coe_inv] using h.comp hi
    exact continuous_induced_rng.2 (Units.continuous_iff.2 ⟨h.congr fun p ↦ (hv p).symm, h'⟩)

/-- The continuous Levi projection is the Levi projection. -/
@[simp]
theorem continuousLeviProjection_apply (p : blockTriangularGroup R b) :
    continuousLeviProjection b R p = leviProjection b R p :=
  (rfl)

/-- The continuous Levi projection sends exactly the block upper unitriangular matrices to `1`. -/
theorem continuousLeviProjection_eq_one_iff (p : blockTriangularGroup R b) :
    continuousLeviProjection b R p = 1 ↔ (p : GL m R) ∈ unitriangularSubgroup b R := by
  rw [continuousLeviProjection_apply, leviProjection_eq_one_iff]

/-- The function underlying the continuous Levi projection is the Levi projection. -/
@[simp]
theorem coe_continuousLeviProjection :
    ⇑(continuousLeviProjection b R) = leviProjection b R :=
  (rfl)

/-- The homomorphism underlying the continuous Levi projection is the Levi projection. -/
@[simp]
theorem toMonoidHom_continuousLeviProjection :
    (continuousLeviProjection b R : blockTriangularGroup R b →* leviSubgroup b R) =
      leviProjection b R :=
  (rfl)

/-- The Levi projection is an open quotient map. -/
theorem isOpenQuotientMap_continuousLeviProjection [IsTopologicalRing R] :
    IsOpenQuotientMap (continuousLeviProjection b R) :=
  MonoidHom.isOpenQuotientMap_of_isQuotientMap <|
    IsQuotientMap.of_inverse (continuous_inclusion leviSubgroup_le_blockTriangularGroup)
      (continuousLeviProjection b R).continuous leviProjection_inclusion

omit [LinearOrder α] in
/-- The Levi subgroup is closed in `GL m R` if `R` is Hausdorff. -/
theorem isClosed_leviSubgroup [T1Space R] : IsClosed (leviSubgroup b R : Set (GL m R)) := by
  convert (isClosed_setOfPred_forall_apply_eq (fun i j ↦ b i ≠ b j) (0 : Matrix m m R)).preimage
    Units.continuous_val
  exact Set.ext fun _ ↦ mem_leviSubgroup b

omit [LinearOrder α] in
/-- The Levi subgroup is locally compact if `GL m R` is and the points of `R` are closed, for
instance over a locally compact Hausdorff ring. -/
instance locallyCompactSpace_leviSubgroup [T1Space R] [LocallyCompactSpace (GL m R)] :
    LocallyCompactSpace (leviSubgroup b R) :=
  isClosed_leviSubgroup.locallyCompactSpace

omit [LinearOrder α] in
/-- The block upper unitriangular matrices for `b'` in the Levi subgroup of `b` form a locally
compact group if `R` is a locally compact Hausdorff ring. -/
instance locallyCompactSpace_unitriangularSubgroup_subgroupOf_leviSubgroup [IsTopologicalRing R]
    [T1Space R] [LocallyCompactSpace R] {β : Type*} [LinearOrder β] {b' : m → β} :
    LocallyCompactSpace ((unitriangularSubgroup b' R).subgroupOf (leviSubgroup b R)) :=
  Subgroup.locallyCompactSpace_subgroupOf_of_isClosed isClosed_leviSubgroup

section SmoothCharacter

variable [IsTopologicalRing R] {A : Type*} [CommMonoid A] {χ₁ χ₂ : Rˣ →* Aˣ}
  {χ : leviSubgroup (id : Fin 2 → Fin 2) R →* Aˣ}

/-- **Smooth characters of the diagonal matrices in `GL₂`**: the character
`!![a, 0; 0, d] ↦ χ₁ a * χ₂ d` is smooth exactly when `χ₁` and `χ₂` are. -/
theorem isSmoothCharacter_leviSubgroup_fin_two_iff
    (h : ∀ a d (ht : GL2Borel.mk a d 0 ∈ leviSubgroup id R), χ ⟨_, ht⟩ = χ₁ a * χ₂ d) :
    IsSmoothCharacter χ ↔ IsSmoothCharacter χ₁ ∧ IsSmoothCharacter χ₂ := by
  have hd (t : Fin 2 → Rˣ) : GeneralLinearGroup.diagonal t = GL2Borel.mk (t 0) (t 1) 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h' (t : Fin 2 → Rˣ) : χ ⟨_, diagGL_mem_leviSubgroup id t⟩ = χ₁ (t 0) * χ₂ (t 1) := by
    rw [← h _ _ (hd t ▸ diagGL_mem_leviSubgroup id t)]
    exact congrArg χ (Subtype.ext (hd t))
  refine ⟨fun hχ ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · -- Restrict `χ` to the matrices with one free diagonal entry.
    have hs (i : Fin 2) := hχ.comp (f := (GeneralLinearGroup.diagonal.comp
      (MonoidHom.mulSingle (fun _ : Fin 2 ↦ Rˣ) i)).codRestrict _
        fun _ ↦ diagGL_mem_leviSubgroup id _)
      ((continuous_diagGL.comp (continuous_mulSingle i)).subtype_mk _)
    constructor
    · convert hs 0
      ext a
      simp [h']
    · convert hs 1
      ext a
      simp [h']
  · -- The diagonal entries are continuous.
    have hle : leviSubgroup (id : Fin 2 → Fin 2) R ≤ upperTriangularGroup (Fin 2) R :=
      leviSubgroup_le_blockTriangularGroup.trans
        (blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id).le
    have he (i : Fin 2) : Continuous ((Pi.evalMonoidHom (fun _ ↦ Rˣ) i).comp
        (UpperTriangularGroup.diag.comp (Subgroup.inclusion hle))) :=
      (continuous_apply i).comp
        (UpperTriangularGroup.continuous_diag.comp (continuous_inclusion hle))
    convert (h₁.comp (he 0)).mul (h₂.comp (he 1))
    refine MonoidHom.ext fun ⟨g, hg⟩ ↦ ?_
    obtain ⟨t, rfl⟩ := (leviSubgroup_eq_range_diagonal_of_injective Function.injective_id R).le hg
    refine (h' t).trans (congrArg₂ (χ₁ · * χ₂ ·) ?_ ?_) <;> ext <;> simp

end SmoothCharacter

section Refinement

variable {β : Type*} [LinearOrder β] {b' : m → β}

variable (b' R) in
/-- For a ranking `b'`, the projection onto the Levi subgroup of `b'` of the parabolic subgroup that
`b'` defines in the Levi subgroup of `b`. -/
def leviSubgroupLeviProjection (b : m → α) :
    (blockTriangularGroup R b').subgroupOf (leviSubgroup b R) →ₜ* leviSubgroup b' R :=
  (continuousLeviProjection b' R).comp
    ((ContinuousMonoidHom.subgroupSubtype (leviSubgroup b R)).subgroupComap
      (blockTriangularGroup R b'))

omit [LinearOrder α] in
/-- The matrix of the projection onto the Levi subgroup of `b'` is the block diagonal part. -/
@[simp]
theorem coe_leviSubgroupLeviProjection
    (g : (blockTriangularGroup R b').subgroupOf (leviSubgroup b R)) :
    ((leviSubgroupLeviProjection R b' b g : GL m R) : Matrix m m R) =
      (g : GL m R).val.blockDiagonalPart b' :=
  (coe_leviProjection _).trans <| congrArg (fun x : GL m R ↦ x.val.blockDiagonalPart b') <|
    ContinuousMonoidHom.subgroupComap_apply_coe
      (ContinuousMonoidHom.subgroupSubtype (leviSubgroup b R)) (blockTriangularGroup R b') g

omit [LinearOrder α] in
/-- The projection onto the Levi subgroup of `b'` sends exactly the block upper unitriangular
matrices to `1`. -/
@[simp]
theorem leviSubgroupLeviProjection_eq_one_iff
    (g : (blockTriangularGroup R b').subgroupOf (leviSubgroup b R)) :
    leviSubgroupLeviProjection R b' b g = 1 ↔ (g : GL m R) ∈ unitriangularSubgroup b' R :=
  (leviProjection_eq_one_iff _).trans <| iff_of_eq <|
    congrArg (· ∈ unitriangularSubgroup b' R) <| ContinuousMonoidHom.subgroupComap_apply_coe
      (ContinuousMonoidHom.subgroupSubtype (leviSubgroup b R)) (blockTriangularGroup R b') g

omit [LinearOrder α] in
/-- **The kernel of the projection onto the Levi subgroup of `b'`** is the block upper unitriangular
subgroup for `b'` of the Levi subgroup of `b`. -/
theorem ker_leviSubgroupLeviProjection :
    (leviSubgroupLeviProjection R b' b :
        (blockTriangularGroup R b').subgroupOf (leviSubgroup b R) →* leviSubgroup b' R).ker =
      ((unitriangularSubgroup b' R).subgroupOf (leviSubgroup b R)).subgroupOf
        ((blockTriangularGroup R b').subgroupOf (leviSubgroup b R)) :=
  Subgroup.ext leviSubgroupLeviProjection_eq_one_iff

variable (R) in
/-- For a ranking `b'` finer than `b`, the inclusion of the Levi subgroup of `b'` into the parabolic
subgroup that `b'` defines in the Levi subgroup of `b`. -/
def leviSubgroupLeviInclusion (h : ∀ i j, b i < b j → b' i < b' j) :
    leviSubgroup b' R →ₜ* (blockTriangularGroup R b').subgroupOf (leviSubgroup b R) where
  toFun g := ⟨⟨g, leviSubgroup_le_of_eq_imp_eq (eq_imp_eq_of_lt_imp_lt h) g.property⟩,
    leviSubgroup_le_blockTriangularGroup g.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

/-- The inclusion of the Levi subgroup of `b'` is the identity on matrices. -/
@[simp]
theorem coe_leviSubgroupLeviInclusion (h : ∀ i j, b i < b j → b' i < b' j)
    (g : leviSubgroup b' R) : ((leviSubgroupLeviInclusion R h g : leviSubgroup b R) : GL m R) = g :=
  (rfl)

/-- The inclusion of the Levi subgroup of `b'` is a section of the projection onto it. -/
@[simp]
theorem leviSubgroupLeviProjection_leviSubgroupLeviInclusion (h : ∀ i j, b i < b j → b' i < b' j)
    (g : leviSubgroup b' R) :
    leviSubgroupLeviProjection R b' b (leviSubgroupLeviInclusion R h g) = g :=
  Subtype.ext <| Units.ext <| (coe_leviSubgroupLeviProjection _).trans <| by
    rw [coe_leviSubgroupLeviInclusion, blockDiagonalPart_eq_of_mem_leviSubgroup b' g.property]

variable (R) in
/-- For a ranking `b'` finer than `b`, the Levi projection for `b` sends the parabolic subgroup of
`b'` onto the parabolic subgroup that `b'` defines in the Levi subgroup of `b`. -/
def leviProjectionRestrict (h : ∀ i j, b i < b j → b' i < b' j) :
    blockTriangularGroup R b' →ₜ* (blockTriangularGroup R b').subgroupOf (leviSubgroup b R) where
  toFun p := ⟨leviProjection b R (Subgroup.inclusion (blockTriangularGroup_le_of_lt_imp_lt h) p),
    (leviProjection_mem_blockTriangularGroup_iff h _).2 p.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  continuous_toFun := ((continuousLeviProjection b R).continuous.comp
    (continuous_inclusion (blockTriangularGroup_le_of_lt_imp_lt h))).subtype_mk _

/-- The restricted Levi projection is the Levi projection. -/
@[simp]
theorem coe_leviProjectionRestrict (h : ∀ i j, b i < b j → b' i < b' j)
    (p : blockTriangularGroup R b') :
    (leviProjectionRestrict R h p : leviSubgroup b R) =
      leviProjection b R (Subgroup.inclusion (blockTriangularGroup_le_of_lt_imp_lt h) p) :=
  (rfl)

/-- Projecting to the Levi subgroup of `b` and then to that of the finer ranking `b'` is projecting
to the Levi subgroup of `b'`. -/
@[simp]
theorem leviSubgroupLeviProjection_leviProjectionRestrict (h : ∀ i j, b i < b j → b' i < b' j)
    (p : blockTriangularGroup R b') :
    leviSubgroupLeviProjection R b' b (leviProjectionRestrict R h p) = leviProjection b' R p := by
  refine Subtype.ext (Units.ext ?_)
  rw [coe_leviSubgroupLeviProjection, coe_leviProjectionRestrict, coe_leviProjection,
    blockDiagonalPart_blockDiagonalPart (eq_imp_eq_of_lt_imp_lt h)]
  exact (coe_leviProjection p).symm

end Refinement

end TauCeti
