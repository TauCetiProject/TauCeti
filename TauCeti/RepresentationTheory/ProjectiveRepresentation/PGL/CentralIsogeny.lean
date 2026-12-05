/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.LiftObstruction
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.DetSubgroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Unique

/-!
# Lifting projective representations through a finite central isogeny

Let `R` be a commutative ring in which every unit has an `n`-th root for each `n ≠ 0`
(`RootableBy Rˣ ℕ`; for instance an algebraically closed field such as `ℂ`, by
`TauCeti.IsAlgClosed.unitsRootableByNat`), `ι` a nonempty finite index type and `D ⊆ Rˣ` a
subgroup. The group `G_D = {A ∈ GL_ι(R) | det A ∈ D}` (`TauCeti.detSubgroup ι D`) is a central
extension `1 → μ_D → G_D → PGL_ι(R) → 1` (`TauCeti.detSubgroupExtension ι D`), where `μ_D` is the
group of scalars `ζ` with `ζ ^ |ι| ∈ D` (`TauCeti.detSubgroupKernel ι D`). When `R` is a domain
(such as `ℂ`) and `D` is finite, `μ_D` is finite and this is a finite central isogeny onto
`PGL_ι(R)`.

For a group `G` and a homomorphism `q : G →* PGL_ι(R)`, the obstruction to lifting `q` to
`G →* G_D` is the class `o_D(q) ∈ H²(G, μ_D)` (trivial action) of the pullback of this extension
along `q` (`TauCeti.detLiftObstruction`, an instance of `GroupExtension.liftObstruction`). It
vanishes exactly when `q` lifts (`TauCeti.detLiftObstruction_eq_zero_iff`), and two lifts differ by
multiplication by a unique homomorphism `G →* μ_D`
(`TauCeti.existsUnique_monoidHom_of_lifts_detSubgroupToPGL`).
In rank one `PGL` is trivial and the obstruction vanishes
(`TauCeti.detLiftObstruction_eq_zero_of_card_eq_one`); moreover `μ_D = D`
(`TauCeti.detSubgroupKernel_eq_of_card_eq_one`), the determinant identifies `G_D` with `D`
(`TauCeti.detSubgroupEquivOfUnique`), and so the lifts of `q` are the homomorphisms `G →* D`
(`TauCeti.liftsEquivOfUnique`).

## Main definitions

* `TauCeti.detLiftObstruction ι D q`: the class `o_D(q)`.
* `TauCeti.detSubgroupEquivOfUnique ι D`: in rank one, `G_D ≃* D` by the determinant.
* `TauCeti.liftsEquivOfUnique ι D q`: in rank one, the lifts of `q` are the homomorphisms
  `G →* D`.

## Main results

* `TauCeti.detLiftObstruction_eq_zero_iff`: **`o_D(q)` vanishes exactly when `q` lifts to `G_D`.**
* `TauCeti.detLiftObstruction_eq_zero_of_card_eq_one`: in rank one `o_D(q)` vanishes.
* `TauCeti.detSubgroupKernel_eq_of_card_eq_one`: in rank one `μ_D = D`.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), proof of Proposition 2.3.4.
-/

public section

namespace TauCeti

open Matrix groupCohomology
open scoped MatrixGroups

attribute [local instance] trivialMulDistribMulAction

section Obstruction

variable (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] {R : Type} [CommRing R]
  [RootableBy Rˣ ℕ] (D : Subgroup Rˣ) {G : Type} [Group G] (q : G →* PGL(ι, R))

/-- **The obstruction `o_D(q) ∈ H²(G, μ_D)`** to lifting `q : G →* PGL_ι(R)` to `G →* G_D`: the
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
    detLiftObstruction ι D q = 0 ↔
      ∃ ρ : G →* detSubgroup ι D, (detSubgroupToPGL ι D).comp ρ = q := by
  rw [detLiftObstruction_def, GroupExtension.liftObstruction_eq_zero_iff,
    detSubgroupExtension_rightHom]

/-- **In rank one the obstruction vanishes.** -/
theorem detLiftObstruction_eq_zero_of_card_eq_one (h : Fintype.card ι = 1) :
    detLiftObstruction ι D q = 0 := by
  obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 h
  exact (detLiftObstruction_eq_zero_iff ι D q).2
    ⟨1, MonoidHom.ext fun _ => Subsingleton.elim _ _⟩

end Obstruction

/-! ### Rank one

The `r = 1` Check of the roadmap: `PGL₁` is trivial, `μ_D = D`, `o_D = 0`
(`TauCeti.detLiftObstruction_eq_zero_of_card_eq_one`) and the lifts are the homomorphisms
`G →* D`. -/

section RankOne

variable (ι : Type*) [Fintype ι] {R : Type*} [CommRing R] (D : Subgroup Rˣ)

/-- **In rank one `μ_D = D`.** -/
theorem detSubgroupKernel_eq_of_card_eq_one (h : Fintype.card ι = 1) :
    detSubgroupKernel ι D = D := by
  ext ζ
  rw [mem_detSubgroupKernel, h, pow_one]

variable [DecidableEq ι] [Unique ι]

/-- **In rank one the determinant identifies `G_D` with `D`**: every invertible `1 × 1` matrix is
the scalar matrix of its determinant. -/
def detSubgroupEquivOfUnique : detSubgroup ι D ≃* D where
  toFun A := ⟨GeneralLinearGroup.det (A : GL ι R), (mem_detSubgroup ι D).1 A.property⟩
  invFun d := ⟨GeneralLinearGroup.scalar ι (d : Rˣ), by
    rw [mem_detSubgroup, GeneralLinearGroup.det_scalar, Fintype.card_unique, pow_one]
    exact d.property⟩
  left_inv A := Subtype.ext (GeneralLinearGroup.eq_scalar_det (A : GL ι R)).symm
  right_inv d := Subtype.ext (by
    change GeneralLinearGroup.det (GeneralLinearGroup.scalar ι (d : Rˣ)) = d
    rw [GeneralLinearGroup.det_scalar, Fintype.card_unique, pow_one])
  map_mul' A B := Subtype.ext (map_mul _ _ _)

@[simp]
theorem coe_detSubgroupEquivOfUnique_apply (A : detSubgroup ι D) :
    (detSubgroupEquivOfUnique ι D A : Rˣ) = GeneralLinearGroup.det (A : GL ι R) :=
  (rfl)

@[simp]
theorem coe_detSubgroupEquivOfUnique_symm_apply (d : D) :
    ((detSubgroupEquivOfUnique ι D).symm d : GL ι R) = GeneralLinearGroup.scalar ι (d : Rˣ) :=
  (rfl)

/-- **In rank one the lifts of `q` are the homomorphisms `G →* D`.** Since `PGL₁` is trivial,
every homomorphism `G →* G_D` lifts `q`, and the determinant identifies these with the
homomorphisms `G →* D`. -/
def liftsEquivOfUnique {G : Type*} [Group G] (q : G →* PGL(ι, R)) :
    {ρ : G →* detSubgroup ι D // (detSubgroupToPGL ι D).comp ρ = q} ≃ (G →* D) :=
  (Equiv.subtypeUnivEquiv fun _ => MonoidHom.ext fun _ => Subsingleton.elim _ _).trans
    (MulEquiv.monoidHomCongrRightEquiv (detSubgroupEquivOfUnique ι D))

@[simp]
theorem coe_liftsEquivOfUnique_apply {G : Type*} [Group G] (q : G →* PGL(ι, R))
    (ρ : {ρ : G →* detSubgroup ι D // (detSubgroupToPGL ι D).comp ρ = q}) (g : G) :
    (liftsEquivOfUnique ι D q ρ g : Rˣ) = GeneralLinearGroup.det (ρ.val g : GL ι R) :=
  (rfl)

end RankOne

end TauCeti
