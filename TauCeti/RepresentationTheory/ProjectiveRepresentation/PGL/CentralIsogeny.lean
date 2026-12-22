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
(`IsRootableBy Rˣ ℕ`; for instance an algebraically closed field such as `ℂ`, by
`TauCeti.IsAlgClosed.unitsIsRootableByNat`), `ι` a nonempty finite index type and `D ⊆ Rˣ` a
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
(`TauCeti.existsUnique_monoidHom_of_lifts_detSubgroupToPGL`). The class is natural under
pullback: for `f : G' →* G`, `o_D(q ∘ f)` is the image of `o_D(q)` under the map
`H²(G, μ_D) → H²(G', μ_D)` induced by `f` and the identity of `μ_D`
(`TauCeti.detLiftObstruction_comp`).
In rank one `PGL` is trivial and the obstruction vanishes
(`TauCeti.detLiftObstruction_eq_zero_of_card_eq_one`).

## Main definitions

* `TauCeti.detLiftObstruction ι D q`: the class `o_D(q)`.

## Main results

* `TauCeti.detLiftObstruction_eq_zero_iff`: **`o_D(q)` vanishes exactly when `q` lifts to `G_D`.**
* `TauCeti.detLiftObstruction_comp`: **naturality of `o_D` under pullback.**
* `TauCeti.detLiftObstruction_eq_zero_of_card_eq_one`: in rank one `o_D(q)` vanishes.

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
  [IsRootableBy Rˣ ℕ] (D : Subgroup Rˣ) {G : Type} [Group G] (q : G →* PGL(ι, R))

/-- **The obstruction `o_D(q) ∈ H²(G, μ_D)`** to lifting `q : G →* PGL_ι(R)` to `G →* G_D`: the
class, for the trivial action of `G` on `μ_D`, of the pullback of the central extension
`TauCeti.detSubgroupExtension ι D` along `q`. -/
noncomputable def detLiftObstruction : H2 (Rep.ofMulDistribMulAction G (detSubgroupKernel ι D)) :=
  (detSubgroupExtension ι D).liftObstruction q
    ((detSubgroupExtension ι D).inducesAction_pullback_of_le_center
      (range_detSubgroupExtension_inl_le_center ι D) q)

/-- `TauCeti.detLiftObstruction` is the lifting obstruction of the extension
`TauCeti.detSubgroupExtension ι D`. -/
theorem detLiftObstruction_def :
    detLiftObstruction ι D q =
      (detSubgroupExtension ι D).liftObstruction q
        ((detSubgroupExtension ι D).inducesAction_pullback_of_le_center
          (range_detSubgroupExtension_inl_le_center ι D) q) :=
  (rfl)

/-- **`o_D(q)` vanishes exactly when `q` lifts to a homomorphism `G →* G_D`.** -/
theorem detLiftObstruction_eq_zero_iff :
    detLiftObstruction ι D q = 0 ↔
      ∃ ρ : G →* detSubgroup ι D, (detSubgroupToPGL ι D).comp ρ = q := by
  rw [detLiftObstruction_def, GroupExtension.liftObstruction_eq_zero_iff,
    detSubgroupExtension_rightHom]

/-- **Naturality of `o_D` under pullback.** For `f : G' →* G`, the obstruction `o_D(q ∘ f)` is the
image of `o_D(q)` under the map `H²(G, μ_D) → H²(G', μ_D)` induced by `f` and the identity of
`μ_D` (`TauCeti.Rep.resOfMulDistribMulActionHom`). -/
theorem detLiftObstruction_comp {G' : Type} [Group G'] (f : G' →* G) :
    detLiftObstruction ι D (q.comp f) =
      groupCohomology.map f (Rep.resOfMulDistribMulActionHom f fun _ _ => rfl) 2
        (detLiftObstruction ι D q) :=
  (detSubgroupExtension ι D).liftObstruction_comp q f _ _

/-- **In rank one the obstruction vanishes.** -/
theorem detLiftObstruction_eq_zero_of_card_eq_one (h : Fintype.card ι = 1) :
    detLiftObstruction ι D q = 0 := by
  obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 h
  exact (detLiftObstruction_eq_zero_iff ι D q).2
    ⟨1, MonoidHom.ext fun _ => Subsingleton.elim _ _⟩

end Obstruction

end TauCeti
