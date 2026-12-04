/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.FieldTheory.IsAlgClosed.Units

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.GroupTheory.GroupExtension.LiftObstruction
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Unique

/-!
# Lifting projective representations through a finite central isogeny

For a commutative ring `R`, a finite index type `ι` with `r = |ι|` and a subgroup `D ⊆ Rˣ`, let
`G_D = {A ∈ GL_ι(R) | det A ∈ D}` (`TauCeti.detSubgroup ι D`). The projection
`G_D → PGL_ι(R)` (`TauCeti.detSubgroupToPGL`) has kernel the scalar matrices `ζ` with
`ζ ^ r ∈ D`, the group `μ_D` (`TauCeti.detSubgroupKernel ι D`). Over an algebraically closed field
`K` it is surjective, since every matrix can be rescaled to determinant one. So, for `ι` nonempty,
`1 → μ_D → G_D → PGL_ι(K) → 1` is a central extension (`TauCeti.detSubgroupExtension ι D`). For
finite `D` the kernel `μ_D` is finite, so this is a finite central isogeny onto `PGL_ι(K)`.

For a group `G` and a homomorphism `q : G →* PGL_ι(K)`, the obstruction to lifting `q` to
`G →* G_D` is the class `o_D(q) ∈ H²(G, μ_D)` (trivial action) of the pullback of this extension
along `q` (`TauCeti.detLiftObstruction`, an instance of `GroupExtension.liftObstruction`). It
vanishes exactly when `q` lifts (`TauCeti.detLiftObstruction_eq_zero_iff`), and two lifts differ by
multiplication by a unique homomorphism `G →* μ_D`
(`TauCeti.existsUnique_monoidHom_of_lifts_detSubgroupToPGL`).
In rank one `PGL` is trivial and the obstruction vanishes
(`TauCeti.detLiftObstruction_eq_zero_of_card_eq_one`).

## Main definitions

* `TauCeti.detSubgroup ι D`: the matrices whose determinant lies in `D`.
* `TauCeti.detSubgroupKernel ι D`: the units `ζ` with `ζ ^ |ι| ∈ D`.
* `TauCeti.detSubgroupToPGL ι D`: the projection `G_D →* PGL_ι(R)`.
* `TauCeti.detSubgroupExtension ι D`: the central extension `1 → μ_D → G_D → PGL_ι(K) → 1`.
* `TauCeti.detLiftObstruction ι D q`: the class `o_D(q)`.

## Main results

* `TauCeti.detSubgroupToPGL_surjective`: the projection is surjective over an algebraically closed
  field.
* `TauCeti.ker_detSubgroupToPGL`: its kernel consists of the scalar matrices in `μ_D`.
* `TauCeti.detLiftObstruction_eq_zero_iff`: **`o_D(q)` vanishes exactly when `q` lifts to `G_D`.**
* `TauCeti.existsUnique_monoidHom_of_lifts_detSubgroupToPGL`: two lifts differ by a unique
  homomorphism to `μ_D`.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), proof of Proposition 2.3.4.
-/

public section

namespace TauCeti

open Matrix groupCohomology
open scoped MatrixGroups

attribute [local instance] trivialMulDistribMulAction

section Subgroups

variable (ι : Type*) [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] (D : Subgroup Rˣ)

/-- The group `G_D` of invertible matrices whose determinant lies in `D`. -/
def detSubgroup : Subgroup (GL ι R) :=
  D.comap GeneralLinearGroup.det

@[simp]
theorem mem_detSubgroup {A : GL ι R} : A ∈ detSubgroup ι D ↔ GeneralLinearGroup.det A ∈ D :=
  Iff.rfl

/-- The group `μ_D` of units `ζ` with `ζ ^ |ι| ∈ D`: the scalars in `detSubgroup ι D`. -/
def detSubgroupKernel : Subgroup Rˣ :=
  D.comap (powMonoidHom (Fintype.card ι))

omit [DecidableEq ι] in
@[simp]
theorem mem_detSubgroupKernel {ζ : Rˣ} : ζ ∈ detSubgroupKernel ι D ↔ ζ ^ Fintype.card ι ∈ D :=
  Iff.rfl

/-- The inclusion of `μ_D` into `G_D` as scalar matrices. -/
def detSubgroupKernelToDetSubgroup : detSubgroupKernel ι D →* detSubgroup ι D :=
  ((GeneralLinearGroup.scalar ι).comp (detSubgroupKernel ι D).subtype).codRestrict _ fun ζ => by
    rw [MonoidHom.comp_apply, mem_detSubgroup, GeneralLinearGroup.det_scalar]
    exact ζ.property

@[simp]
theorem coe_detSubgroupKernelToDetSubgroup (ζ : detSubgroupKernel ι D) :
    (detSubgroupKernelToDetSubgroup ι D ζ : GL ι R) = GeneralLinearGroup.scalar ι (ζ : Rˣ) :=
  (rfl)

theorem detSubgroupKernelToDetSubgroup_injective [Nonempty ι] :
    Function.Injective (detSubgroupKernelToDetSubgroup ι D) := by
  intro ζ ζ' h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have := congrArg (fun A : detSubgroup ι D => ((A : GL ι R) : Matrix ι ι R) i i) h
  simp only [coe_detSubgroupKernelToDetSubgroup, GeneralLinearGroup.coe_scalar,
    scalar_apply, diagonal_apply_eq] at this
  exact Subtype.ext (Units.ext this)

/-- The projection `G_D →* PGL_ι(R)`. -/
def detSubgroupToPGL : detSubgroup ι D →* PGL(ι, R) :=
  ProjGenLinGroup.mk.comp (detSubgroup ι D).subtype

@[simp]
theorem detSubgroupToPGL_apply (A : detSubgroup ι D) :
    detSubgroupToPGL ι D A = ProjGenLinGroup.mk (A : GL ι R) :=
  (rfl)

/-- **The kernel of `G_D → PGL_ι(R)` is `μ_D`**, embedded as scalar matrices. -/
theorem ker_detSubgroupToPGL :
    (detSubgroupToPGL ι D).ker = (detSubgroupKernelToDetSubgroup ι D).range := by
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
theorem range_detSubgroupKernelToDetSubgroup_le_center :
    (detSubgroupKernelToDetSubgroup ι D).range ≤ Subgroup.center (detSubgroup ι D) := by
  rintro _ ⟨ζ, rfl⟩
  refine Subgroup.mem_center_iff.2 fun A => Subtype.ext ?_
  exact (GeneralLinearGroup.scalar_commute (ζ : Rˣ) (A : GL ι R)).symm

/-- **Two lifts of `q : G →* PGL_ι(R)` to `G_D` differ by a unique homomorphism to `μ_D`**: if
`ρ₁` and `ρ₂` both lift `q`, there is exactly one `χ : G →* μ_D` with `ρ₂ g = χ g · ρ₁ g`. -/
theorem existsUnique_monoidHom_of_lifts_detSubgroupToPGL [Nonempty ι] {G : Type*} [Group G]
    {q : G →* PGL(ι, R)} {ρ₁ ρ₂ : G →* detSubgroup ι D}
    (h₁ : (detSubgroupToPGL ι D).comp ρ₁ = q) (h₂ : (detSubgroupToPGL ι D).comp ρ₂ = q) :
    ∃! χ : G →* detSubgroupKernel ι D,
      ∀ g, (ρ₂ g : GL ι R) = GeneralLinearGroup.scalar ι (χ g : Rˣ) * ρ₁ g := by
  obtain ⟨χ, hχ, huniq⟩ := MonoidHom.existsUnique_eq_mul_of_comp_eq
    (detSubgroupKernelToDetSubgroup_injective ι D)
    (range_detSubgroupKernelToDetSubgroup_le_center ι D) (ker_detSubgroupToPGL ι D)
    (h₁.trans h₂.symm)
  refine ⟨χ, fun g => congrArg Subtype.val (hχ g), fun χ' hχ' => huniq χ' fun g => ?_⟩
  exact Subtype.ext (hχ' g)

end Subgroups

section AlgClosed

variable (ι : Type*) [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] [IsAlgClosed K]
  (D : Subgroup Kˣ)

/-- **The projection `G_D → PGL_ι(K)` is surjective** over an algebraically closed field. -/
theorem detSubgroupToPGL_surjective :
    Function.Surjective (detSubgroupToPGL ι D) := by
  intro x
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    have : Subsingleton PGL(ι, K) := ProjGenLinGroup.mk_surjective.subsingleton
    exact ⟨1, Subsingleton.elim _ _⟩
  | inr _ =>
    -- Every unit of `K` has a `|ι|`-th root, so `PSL → PGL` is onto: every class has a
    -- representative of determinant one.
    obtain ⟨y, rfl⟩ := ProjectiveSpecialLinearGroup.toPGL_surj_of_roots
      (RootableBy.surjective_pow Kˣ ℕ Fintype.card_ne_zero) x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    refine ⟨⟨SpecialLinearGroup.toGL g, by simp [D.one_mem]⟩, ?_⟩
    rw [detSubgroupToPGL_apply, ProjectiveSpecialLinearGroup.toPGL_mk]

/-- **The central extension `1 → μ_D → G_D → PGL_ι(K) → 1`**, over an algebraically closed field
and for nonempty `ι`. For finite `D` it is a finite central isogeny. -/
noncomputable def detSubgroupExtension [Nonempty ι] :
    GroupExtension (detSubgroupKernel ι D) (detSubgroup ι D) PGL(ι, K) where
  inl := detSubgroupKernelToDetSubgroup ι D
  rightHom := detSubgroupToPGL ι D
  inl_injective := detSubgroupKernelToDetSubgroup_injective ι D
  range_inl_eq_ker_rightHom := (ker_detSubgroupToPGL ι D).symm
  rightHom_surjective := detSubgroupToPGL_surjective ι D

@[simp]
theorem detSubgroupExtension_inl [Nonempty ι] :
    (detSubgroupExtension ι D).inl = detSubgroupKernelToDetSubgroup ι D :=
  (rfl)

@[simp]
theorem detSubgroupExtension_rightHom [Nonempty ι] :
    (detSubgroupExtension ι D).rightHom = detSubgroupToPGL ι D :=
  (rfl)

theorem range_detSubgroupExtension_inl_le_center [Nonempty ι] :
    (detSubgroupExtension ι D).inl.range ≤ Subgroup.center (detSubgroup ι D) :=
  range_detSubgroupKernelToDetSubgroup_le_center ι D

end AlgClosed

section Obstruction

variable (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] {K : Type} [Field K] [IsAlgClosed K]
  (D : Subgroup Kˣ) {G : Type} [Group G] (q : G →* PGL(ι, K))

/-- **The obstruction `o_D(q) ∈ H²(G, μ_D)`** to lifting `q : G →* PGL_ι(K)` to `G →* G_D`: the
class, for the trivial action of `G` on `μ_D`, of the pullback of the central extension
`TauCeti.detSubgroupExtension ι D` along `q`. -/
noncomputable def detLiftObstruction : H2 (Rep.ofMulDistribMulAction G (detSubgroupKernel ι D)) :=
  (detSubgroupExtension ι D).liftObstruction (range_detSubgroupExtension_inl_le_center ι D) q

/-- `TauCeti.detLiftObstruction` is the lifting obstruction of the extension
`TauCeti.detSubgroupExtension ι D`. -/
theorem detLiftObstruction_def :
    detLiftObstruction ι D q =
      (detSubgroupExtension ι D).liftObstruction (range_detSubgroupExtension_inl_le_center ι D) q :=
  (rfl)

/-- **`o_D(q)` vanishes exactly when `q` lifts to a homomorphism `G →* G_D`.** -/
theorem detLiftObstruction_eq_zero_iff :
    detLiftObstruction ι D q = 0 ↔ ∃ ρ : G →* detSubgroup ι D, (detSubgroupToPGL ι D).comp ρ = q :=
  GroupExtension.liftObstruction_eq_zero_iff _ _ q

/-- **In rank one the obstruction vanishes.** -/
theorem detLiftObstruction_eq_zero_of_card_eq_one (h : Fintype.card ι = 1) :
    detLiftObstruction ι D q = 0 := by
  obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 h
  exact (detLiftObstruction_eq_zero_iff ι D q).2
    ⟨1, MonoidHom.ext fun _ => Subsingleton.elim _ _⟩

end Obstruction

end TauCeti
