/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.GroupTheory.GroupExtension.LiftObstruction

/-!
# Lifting projective representations through a finite central isogeny

For a field `K`, a finite index type `ι` with `r = |ι|` and a subgroup `D ⊆ Kˣ`, let
`G_D = {A ∈ GL_ι(K) | det A ∈ D}` (`TauCeti.detSubgroup ι D`). The projection
`G_D → PGL_ι(K)` (`TauCeti.detSubgroupToPGL`) has kernel the scalar matrices `ζ` with
`ζ ^ r ∈ D`, the group `μ_D` (`TauCeti.detIsogenyKernel ι D`); over an algebraically closed field
it is surjective, since every matrix can be rescaled to determinant one. So, for `ι` nonempty,
`1 → μ_D → G_D → PGL_ι(K) → 1` is a central extension (`TauCeti.detIsogeny ι D`). For finite `D`
this is the finite central isogeny of the mapping class group roadmap.

For a group `G` and a homomorphism `q : G →* PGL_ι(K)`, the obstruction to lifting `q` to
`G →* G_D` is the class `o_D(q) ∈ H²(G, μ_D)` (trivial action) of the pullback of this extension
along `q` (`TauCeti.detLiftObstruction`, an instance of `GroupExtension.liftObstruction`). It
vanishes exactly when `q` lifts (`TauCeti.detLiftObstruction_eq_zero_iff`), and two lifts differ by
multiplication by a unique homomorphism `G →* μ_D`
(`TauCeti.existsUnique_detIsogenyKernel_of_lifts`).
In rank one `PGL` is trivial and the obstruction vanishes
(`TauCeti.detLiftObstruction_eq_zero_of_card_eq_one`).

## Main definitions

* `TauCeti.detSubgroup ι D`: the matrices whose determinant lies in `D`.
* `TauCeti.detIsogenyKernel ι D`: the units `ζ` with `ζ ^ |ι| ∈ D`.
* `TauCeti.detSubgroupToPGL ι D`: the projection `G_D →* PGL_ι(K)`.
* `TauCeti.detIsogeny ι D`: the central extension `1 → μ_D → G_D → PGL_ι(K) → 1`.
* `TauCeti.detLiftObstruction ι D q`: the class `o_D(q)`.

## Main results

* `TauCeti.detSubgroupToPGL_surjective`: the projection is surjective over an algebraically closed
  field.
* `TauCeti.ker_detSubgroupToPGL`: its kernel consists of the scalar matrices in `μ_D`.
* `TauCeti.detLiftObstruction_eq_zero_iff`: **`o_D(q)` vanishes exactly when `q` lifts to `G_D`.**
* `TauCeti.existsUnique_detIsogenyKernel_of_lifts`: two lifts differ by a unique homomorphism to
  `μ_D`.

## References

The construction is that of TauCetiRoadmap's MappingClassGroupsAndCanonicalRepresentations §1.2,
following Landesman–Litt, proof of Proposition 2.3.4.
-/

public section

namespace TauCeti

open Matrix groupCohomology
open scoped MatrixGroups

attribute [local instance] trivialMulDistribMulAction

section Subgroups

variable (ι : Type*) [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] (D : Subgroup Kˣ)

/-- The group `G_D` of invertible matrices whose determinant lies in `D`. -/
def detSubgroup : Subgroup (GL ι K) :=
  D.comap GeneralLinearGroup.det

theorem mem_detSubgroup {A : GL ι K} : A ∈ detSubgroup ι D ↔ GeneralLinearGroup.det A ∈ D :=
  Iff.rfl

/-- The group `μ_D` of units `ζ` with `ζ ^ |ι| ∈ D`: the scalars in `detSubgroup ι D`. -/
def detIsogenyKernel : Subgroup Kˣ :=
  D.comap (powMonoidHom (Fintype.card ι))

omit [DecidableEq ι] in
theorem mem_detIsogenyKernel {ζ : Kˣ} : ζ ∈ detIsogenyKernel ι D ↔ ζ ^ Fintype.card ι ∈ D :=
  Iff.rfl

/-- The inclusion of `μ_D` into `G_D` as scalar matrices. -/
def detIsogenyKernelToDetSubgroup : detIsogenyKernel ι D →* detSubgroup ι D :=
  ((GeneralLinearGroup.scalar ι).comp (detIsogenyKernel ι D).subtype).codRestrict _ fun ζ => by
    rw [MonoidHom.comp_apply, mem_detSubgroup, GeneralLinearGroup.det_scalar]
    exact ζ.property

@[simp]
theorem coe_detIsogenyKernelToDetSubgroup (ζ : detIsogenyKernel ι D) :
    (detIsogenyKernelToDetSubgroup ι D ζ : GL ι K) = GeneralLinearGroup.scalar ι (ζ : Kˣ) :=
  (rfl)

theorem detIsogenyKernelToDetSubgroup_injective [Nonempty ι] :
    Function.Injective (detIsogenyKernelToDetSubgroup ι D) := by
  intro ζ ζ' h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have := congrArg (fun A : detSubgroup ι D => ((A : GL ι K) : Matrix ι ι K) i i) h
  simp only [coe_detIsogenyKernelToDetSubgroup, GeneralLinearGroup.coe_scalar,
    scalar_apply, diagonal_apply_eq] at this
  exact Subtype.ext (Units.ext this)

/-- The projection `G_D →* PGL_ι(K)`. -/
def detSubgroupToPGL : detSubgroup ι D →* PGL(ι, K) :=
  ProjGenLinGroup.mk.comp (detSubgroup ι D).subtype

@[simp]
theorem detSubgroupToPGL_apply (A : detSubgroup ι D) :
    detSubgroupToPGL ι D A = ProjGenLinGroup.mk (A : GL ι K) :=
  (rfl)

/-- **The projection `G_D → PGL_ι(K)` is surjective** over an algebraically closed field: an
invertible matrix `A` becomes an element of `G_D`, indeed of determinant one, after division by an
`|ι|`-th root of `det A`. -/
theorem detSubgroupToPGL_surjective [IsAlgClosed K] :
    Function.Surjective (detSubgroupToPGL ι D) := by
  intro x
  obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective x
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    refine ⟨⟨A, ?_⟩, rfl⟩
    rw [mem_detSubgroup, show GeneralLinearGroup.det A = 1 from Units.ext (by simp)]
    exact D.one_mem
  | inr _ =>
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((GeneralLinearGroup.det A : Kˣ) : K)
      (Fintype.card_pos (α := ι))
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_pow Fintype.card_pos.ne'] at hc
      exact (Units.ne_zero _) hc.symm
    let u : Kˣ := Units.mk0 c hc0
    refine ⟨⟨GeneralLinearGroup.scalar ι u⁻¹ * A, ?_⟩, ?_⟩
    · rw [mem_detSubgroup, map_mul, GeneralLinearGroup.det_scalar]
      have : GeneralLinearGroup.det A = u ^ Fintype.card ι := Units.ext (by simp [u, hc])
      rw [this, inv_pow, inv_mul_cancel]
      exact D.one_mem
    · simp [ProjGenLinGroup.mk_scalar]

/-- **The kernel of `G_D → PGL_ι(K)` is `μ_D`**, embedded as scalar matrices. -/
theorem ker_detSubgroupToPGL :
    (detSubgroupToPGL ι D).ker = (detIsogenyKernelToDetSubgroup ι D).range := by
  ext A
  rw [MonoidHom.mem_ker, detSubgroupToPGL_apply, ProjGenLinGroup.mk_eq_one,
    GeneralLinearGroup.center_eq_range_scalar]
  constructor
  · rintro ⟨ζ, hζ⟩
    refine ⟨⟨ζ, ?_⟩, Subtype.ext hζ⟩
    have := (mem_detSubgroup ι D).1 A.property
    rwa [← hζ, GeneralLinearGroup.det_scalar] at this
  · rintro ⟨ζ, rfl⟩
    exact ⟨ζ, rfl⟩

/-- `μ_D` is central in `G_D`. -/
theorem range_detIsogenyKernelToDetSubgroup_le_center :
    (detIsogenyKernelToDetSubgroup ι D).range ≤ Subgroup.center (detSubgroup ι D) := by
  rintro _ ⟨ζ, rfl⟩
  refine Subgroup.mem_center_iff.2 fun A => Subtype.ext ?_
  exact (GeneralLinearGroup.scalar_commute (ζ : Kˣ) (A : GL ι K)).symm

/-- **The central isogeny `1 → μ_D → G_D → PGL_ι(K) → 1`**, over an algebraically closed field and
for nonempty `ι`. -/
noncomputable def detIsogeny [IsAlgClosed K] [Nonempty ι] :
    GroupExtension (detIsogenyKernel ι D) (detSubgroup ι D) PGL(ι, K) where
  inl := detIsogenyKernelToDetSubgroup ι D
  rightHom := detSubgroupToPGL ι D
  inl_injective := detIsogenyKernelToDetSubgroup_injective ι D
  range_inl_eq_ker_rightHom := (ker_detSubgroupToPGL ι D).symm
  rightHom_surjective := detSubgroupToPGL_surjective ι D

@[simp]
theorem detIsogeny_inl [IsAlgClosed K] [Nonempty ι] :
    (detIsogeny ι D).inl = detIsogenyKernelToDetSubgroup ι D :=
  (rfl)

@[simp]
theorem detIsogeny_rightHom [IsAlgClosed K] [Nonempty ι] :
    (detIsogeny ι D).rightHom = detSubgroupToPGL ι D :=
  (rfl)

theorem range_detIsogeny_inl_le_center [IsAlgClosed K] [Nonempty ι] :
    (detIsogeny ι D).inl.range ≤ Subgroup.center (detSubgroup ι D) :=
  range_detIsogenyKernelToDetSubgroup_le_center ι D

/-- **Two lifts of `q : G →* PGL_ι(K)` to `G_D` differ by a unique homomorphism to `μ_D`**: if
`ρ₁` and `ρ₂` both lift `q`, there is exactly one `χ : G →* μ_D` with `ρ₂ g = χ g · ρ₁ g`. -/
theorem existsUnique_detIsogenyKernel_of_lifts [Nonempty ι] {G : Type*} [Group G]
    {q : G →* PGL(ι, K)} {ρ₁ ρ₂ : G →* detSubgroup ι D}
    (h₁ : (detSubgroupToPGL ι D).comp ρ₁ = q) (h₂ : (detSubgroupToPGL ι D).comp ρ₂ = q) :
    ∃! χ : G →* detIsogenyKernel ι D,
      ∀ g, (ρ₂ g : GL ι K) = GeneralLinearGroup.scalar ι (χ g : Kˣ) * ρ₁ g := by
  obtain ⟨χ, hχ, huniq⟩ := MonoidHom.existsUnique_eq_mul_of_comp_eq
    (detIsogenyKernelToDetSubgroup_injective ι D)
    (range_detIsogenyKernelToDetSubgroup_le_center ι D) (ker_detSubgroupToPGL ι D)
    (h₁.trans h₂.symm)
  refine ⟨χ, fun g => congrArg Subtype.val (hχ g), fun χ' hχ' => huniq χ' fun g => ?_⟩
  exact Subtype.ext (hχ' g)

end Subgroups

section Obstruction

variable (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] {K : Type} [Field K] [IsAlgClosed K]
  (D : Subgroup Kˣ) {G : Type} [Group G] (q : G →* PGL(ι, K))

/-- **The obstruction `o_D(q) ∈ H²(G, μ_D)`** to lifting `q : G →* PGL_ι(K)` to `G →* G_D`: the
class, for the trivial action of `G` on `μ_D`, of the pullback of the central isogeny
`TauCeti.detIsogeny ι D` along `q`. -/
noncomputable def detLiftObstruction : H2 (Rep.ofMulDistribMulAction G (detIsogenyKernel ι D)) :=
  (detIsogeny ι D).liftObstruction (range_detIsogeny_inl_le_center ι D) q

/-- **`o_D(q)` vanishes exactly when `q` lifts to a homomorphism `G →* G_D`.** -/
theorem detLiftObstruction_eq_zero_iff :
    detLiftObstruction ι D q = 0 ↔ ∃ ρ : G →* detSubgroup ι D, (detSubgroupToPGL ι D).comp ρ = q :=
  GroupExtension.liftObstruction_eq_zero_iff _ _ q

/-- **In rank one the obstruction vanishes**: `PGL₁(K)` is trivial, so `q` is trivial and lifts. -/
theorem detLiftObstruction_eq_zero_of_card_eq_one (h : Fintype.card ι = 1) :
    detLiftObstruction ι D q = 0 := by
  refine (detLiftObstruction_eq_zero_iff ι D q).2 ⟨1, ?_⟩
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 h
  ext g
  obtain ⟨A, hA⟩ := ProjGenLinGroup.mk_surjective (q g)
  rw [MonoidHom.comp_apply, MonoidHom.one_apply, map_one, ← hA, eq_comm,
    ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  refine ⟨(A : Matrix ι ι K) i i, ?_⟩
  ext j k
  rw [hi j, hi k]
  simp

end Obstruction

end TauCeti
