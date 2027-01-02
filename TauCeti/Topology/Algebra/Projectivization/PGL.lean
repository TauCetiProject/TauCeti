/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.GroupTheory.QuotientGroup.Congr
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Center
public import TauCeti.LinearAlgebra.Projectivization.Action
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ProjGenLinGroup
public import TauCeti.Topology.Algebra.Projectivization.Ray

/-!
# The projective general linear group and its action on projective space

For a real vector space `V`, this file defines `TauCeti.PGL V = GL(V) / ℝ^×` as the quotient
`LinearMap.GeneralLinearGroup ℝ V ⧸ Subgroup.center` with its quotient topology, and proves that
it is a Hausdorff topological group acting jointly continuously on `ℙ(V)`.

For a finite basis `b` of `V`, the induced map on the quotient of `b.matrixLinearContinuousMulEquiv`
identifies `TauCeti.PGL V` with Mathlib's `Matrix.ProjGenLinGroup ι ℝ` as a topological group, and
the matrix projective general linear group acts jointly continuously on `ℙ ℝ (ι → ℝ)`.

The general group `TauCeti.PGL` is deliberately not named `Projectivization.PGL`, which is
Mathlib's notation for the matrix group and already carries `Projectivization.PGL.mk_smul_mk`.

## Main results

* `TauCeti.PGL`: the projective general linear group `GL(V) / ℝ^×`.
* `TauCeti.instT3SpacePGL`, `TauCeti.instT2SpacePGL`: `PGL(V)` is regular Hausdorff.
* `TauCeti.pglMk_smul`: the class of `g` acts on `ℙ(V)` as `g` does.
* `TauCeti.instContinuousSMulPGL`: `PGL(V)` acts jointly continuously on `ℙ(V)`.
* `TauCeti.pglMatrixContinuousMulEquiv`: a basis identifies `PGL(V)` with `PGL(ι, ℝ)`.
* `Matrix.ProjGenLinGroup.instContinuousSMul`: `PGL(ι, ℝ)` acts jointly continuously on
  `ℙ ℝ (ι → ℝ)`.
-/

public section

open Set Topology
open scoped LinearAlgebra.Projectivization MatrixGroups

namespace TauCeti

section Center

variable {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]

/-- In a Hausdorff topological group the centre is closed: it is the intersection over `h` of the
equalizers of `g ↦ gh` and `g ↦ hg`. -/
theorem isClosed_center : IsClosed (Subgroup.center G : Set G) := by
  have hset : (Subgroup.center G : Set G) = ⋂ h : G, {g : G | g * h = h * g} := by
    ext g
    simp [Subgroup.mem_center_iff, eq_comm]
  rw [hset]
  exact isClosed_iInter fun h =>
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)

end Center

section PGL

variable (V : Type*) [AddCommGroup V] [Module ℝ V]

/-- The projective general linear group of a real vector space `V`, the quotient of `GL(V)` by its
centre `ℝ^×` of nonzero scalars. -/
abbrev PGL : Type _ :=
  LinearMap.GeneralLinearGroup ℝ V ⧸ Subgroup.center (LinearMap.GeneralLinearGroup ℝ V)

end PGL

section Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The quotient topology on `TauCeti.PGL V` from `GL(V)`. -/
instance instTopologicalSpacePGL : TopologicalSpace (PGL V) :=
  inferInstanceAs (TopologicalSpace (LinearMap.GeneralLinearGroup ℝ V ⧸
    Subgroup.center (LinearMap.GeneralLinearGroup ℝ V)))

/-- `TauCeti.PGL V` is a topological group. -/
instance instIsTopologicalGroupPGL : IsTopologicalGroup (PGL V) :=
  inferInstanceAs (IsTopologicalGroup (LinearMap.GeneralLinearGroup ℝ V ⧸
    Subgroup.center (LinearMap.GeneralLinearGroup ℝ V)))

/-- The centre of `GL(V)` is closed, so `TauCeti.PGL V` is regular Hausdorff. -/
instance instT3SpacePGL : T3Space (PGL V) := by
  let _ : IsClosed (Subgroup.center (LinearMap.GeneralLinearGroup ℝ V) :
      Set (LinearMap.GeneralLinearGroup ℝ V)) := isClosed_center
  infer_instance

/-- `TauCeti.PGL V` is Hausdorff. -/
instance instT2SpacePGL : T2Space (PGL V) := inferInstance

/-- The projection `GL(V) → TauCeti.PGL V` is an open quotient map. -/
theorem isOpenQuotientMap_pglMk :
    IsOpenQuotientMap (QuotientGroup.mk : LinearMap.GeneralLinearGroup ℝ V → PGL V) :=
  QuotientGroup.isOpenQuotientMap_mk

end Topology

section Action

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The action of `GL(V)` on `ℙ(V)` is trivial on scalar automorphisms. -/
theorem center_smul_eq_self {g : LinearMap.GeneralLinearGroup ℝ V}
    (hg : g ∈ Subgroup.center (LinearMap.GeneralLinearGroup ℝ V)) (x : ℙ ℝ V) :
    g • x = x := by
  obtain ⟨a, ha⟩ := LinearMap.GeneralLinearGroup.mem_center_iff_exists_eq_smul_one.mp hg
  refine TauCeti.Projectivization.smul_eq_of_smul_rep_eq_smul (q := x) (c := a) ?_
  change (g : Module.End ℝ V) x.rep = a • x.rep
  rw [ha]
  simp

/-- A `MulAction` of a group `G` descends to `G ⧸ N` when `N` acts trivially. -/
@[instance_reducible, expose]
def quotientMulAction {G α : Type*} [Group G] (N : Subgroup G) [N.Normal] [MulAction G α]
    (h : ∀ g ∈ N, ∀ a : α, g • a = a) : MulAction (G ⧸ N) α :=
  MulAction.ofEndHom <| QuotientGroup.lift N MulAction.toEndHom fun g hg => by
    funext a
    exact h g hg a

/-- The descended action of `TauCeti.PGL V` on `ℙ(V)`. -/
noncomputable instance instMulActionPGL : MulAction (PGL V) (ℙ ℝ V) :=
  quotientMulAction (Subgroup.center (LinearMap.GeneralLinearGroup ℝ V))
    fun _ hg x => center_smul_eq_self hg x

omit [FiniteDimensional ℝ V] in
/-- The class of `g ∈ GL(V)` acts on `ℙ(V)` as `g` does. -/
@[simp]
theorem pglMk_smul (g : LinearMap.GeneralLinearGroup ℝ V) (x : ℙ ℝ V) :
    @SMul.smul (PGL V) (ℙ ℝ V) _ (QuotientGroup.mk g) x =
      @SMul.smul (LinearMap.GeneralLinearGroup ℝ V) (ℙ ℝ V) _ g x :=
  rfl

/-- **Joint continuity of the action of `TauCeti.PGL V` on `ℙ(V)`.** -/
instance instContinuousSMulPGL : ContinuousSMul (PGL V) (ℙ ℝ V) where
  continuous_smul := by
    rw [(QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center
      (LinearMap.GeneralLinearGroup ℝ V))).prodMap IsOpenQuotientMap.id
        |>.isQuotientMap.continuous_iff]
    have hfun : (fun p : PGL V × ℙ ℝ V => p.1 • p.2) ∘
        Prod.map (QuotientGroup.mk : LinearMap.GeneralLinearGroup ℝ V → PGL V) id =
        fun p : LinearMap.GeneralLinearGroup ℝ V × ℙ ℝ V => p.1 • p.2 := by
      funext p
      exact pglMk_smul p.1 p.2
    rw [hfun]
    exact continuous_smul

end Action

section Matrix

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A basis identifies `GL(V)` with the matrix general linear group as a topological group. -/
@[expose]
noncomputable def matrixGeneralLinearContinuousMulEquiv (b : Module.Basis ι ℝ V) :
    Matrix.GeneralLinearGroup ι ℝ ≃ₜ* LinearMap.GeneralLinearGroup ℝ V :=
  (b.matrixLinearContinuousMulEquiv).trans
    (TauCeti.generalLinearContinuousMulEquiv (K := ℝ) (V := V)).symm

/-- A basis identifies `TauCeti.PGL V` with `Matrix.ProjGenLinGroup ι ℝ` as a topological
group. -/
@[expose]
noncomputable def pglMatrixContinuousMulEquiv (b : Module.Basis ι ℝ V) :
    PGL V ≃ₜ* Matrix.ProjGenLinGroup ι ℝ := by
  let eGL := matrixGeneralLinearContinuousMulEquiv b
  have hcenter : (Subgroup.center (Matrix.GeneralLinearGroup ι ℝ)).map
      (eGL : Matrix.GeneralLinearGroup ι ℝ →* LinearMap.GeneralLinearGroup ℝ V) =
      Subgroup.center (LinearMap.GeneralLinearGroup ℝ V) :=
    _root_.Subgroup.map_equiv_eq_of_forall_mem_iff eGL.toMulEquiv fun x =>
      MulEquivClass.apply_mem_center_iff eGL.toMulEquiv
  let q : Matrix.ProjGenLinGroup ι ℝ ≃* PGL V :=
    QuotientGroup.congr (Subgroup.center (Matrix.GeneralLinearGroup ι ℝ))
      (Subgroup.center (LinearMap.GeneralLinearGroup ℝ V)) eGL.toMulEquiv hcenter
  refine
    { toMulEquiv := q.symm
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · refine (QuotientGroup.isQuotientMap_mk (N := Subgroup.center
      (LinearMap.GeneralLinearGroup ℝ V))).continuous_iff.mpr ?_
    have hcomp : q.symm.toFun ∘
        (QuotientGroup.mk : LinearMap.GeneralLinearGroup ℝ V → PGL V) =
        (Matrix.ProjGenLinGroup.mk : Matrix.GeneralLinearGroup ι ℝ →
          Matrix.ProjGenLinGroup ι ℝ) ∘ eGL.symm := by
      funext g
      change (q.symm : PGL V → Matrix.ProjGenLinGroup ι ℝ) (QuotientGroup.mk g) = _
      change (QuotientGroup.congr (Subgroup.center (Matrix.GeneralLinearGroup ι ℝ))
          (Subgroup.center (LinearMap.GeneralLinearGroup ℝ V)) eGL.toMulEquiv hcenter).symm
          (QuotientGroup.mk g) = Matrix.ProjGenLinGroup.mk (eGL.symm g)
      rw [QuotientGroup.congr_symm, QuotientGroup.congr_mk]
      rfl
    rw [hcomp]
    exact Matrix.ProjGenLinGroup.continuous_mk.comp eGL.symm.continuous
  · have hq : Continuous (q : Matrix.ProjGenLinGroup ι ℝ → PGL V) := by
      refine (Matrix.ProjGenLinGroup.isQuotientMap_mk (n := ι) (R := ℝ)).continuous_iff.mpr ?_
      have hcomp : (q : Matrix.ProjGenLinGroup ι ℝ → PGL V) ∘
          (Matrix.ProjGenLinGroup.mk : Matrix.GeneralLinearGroup ι ℝ →
            Matrix.ProjGenLinGroup ι ℝ) =
          (QuotientGroup.mk : LinearMap.GeneralLinearGroup ℝ V → PGL V) ∘ eGL := by
        funext g
        change (QuotientGroup.congr (Subgroup.center (Matrix.GeneralLinearGroup ι ℝ))
            (Subgroup.center (LinearMap.GeneralLinearGroup ℝ V)) eGL.toMulEquiv hcenter)
            (Matrix.ProjGenLinGroup.mk g) = QuotientGroup.mk (eGL g)
        rw [show Matrix.ProjGenLinGroup.mk g =
            QuotientGroup.mk' (Subgroup.center (Matrix.GeneralLinearGroup ι ℝ)) g from rfl]
        rw [QuotientGroup.congr_mk']
        rfl
      rw [hcomp]
      exact QuotientGroup.continuous_mk.comp eGL.continuous
    exact hq

omit [FiniteDimensional ℝ V] in
/-- On a matrix class, `pglMatrixContinuousMulEquiv` is the image under the basis equivalence. -/
@[simp]
theorem pglMatrixContinuousMulEquiv_mk (b : Module.Basis ι ℝ V)
    (g : Matrix.GeneralLinearGroup ι ℝ) :
    pglMatrixContinuousMulEquiv b (QuotientGroup.mk (matrixGeneralLinearContinuousMulEquiv b g)) =
      Matrix.ProjGenLinGroup.mk g := by
  let eGL := matrixGeneralLinearContinuousMulEquiv b
  have hcenter : (Subgroup.center (Matrix.GeneralLinearGroup ι ℝ)).map
      (eGL : Matrix.GeneralLinearGroup ι ℝ →* LinearMap.GeneralLinearGroup ℝ V) =
      Subgroup.center (LinearMap.GeneralLinearGroup ℝ V) :=
    _root_.Subgroup.map_equiv_eq_of_forall_mem_iff eGL.toMulEquiv fun x =>
      MulEquivClass.apply_mem_center_iff eGL.toMulEquiv
  change (QuotientGroup.congr (Subgroup.center (Matrix.GeneralLinearGroup ι ℝ))
      (Subgroup.center (LinearMap.GeneralLinearGroup ℝ V)) eGL.toMulEquiv hcenter).symm
    (QuotientGroup.mk (eGL g)) = Matrix.ProjGenLinGroup.mk g
  change (QuotientGroup.congr (Subgroup.center (Matrix.GeneralLinearGroup ι ℝ))
      (Subgroup.center (LinearMap.GeneralLinearGroup ℝ V)) eGL.toMulEquiv hcenter).symm
    (QuotientGroup.mk' (Subgroup.center (LinearMap.GeneralLinearGroup ℝ V)) (eGL.toMulEquiv g)) =
    QuotientGroup.mk' (Subgroup.center (Matrix.GeneralLinearGroup ι ℝ)) g
  have hq := QuotientGroup.congr_mk' (Subgroup.center (Matrix.GeneralLinearGroup ι ℝ))
    (Subgroup.center (LinearMap.GeneralLinearGroup ℝ V)) eGL.toMulEquiv hcenter g
  rw [← hq]
  exact MulEquiv.symm_apply_apply _ _

end Matrix

end TauCeti

namespace Matrix.ProjGenLinGroup

section ContinuousSMul

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Joint continuity of the action of `PGL(ι, ℝ)` on `ℙ ℝ (ι → ℝ)`.** -/
instance instContinuousSMul : ContinuousSMul (Matrix.ProjGenLinGroup ι ℝ) (ℙ ℝ (ι → ℝ)) where
  continuous_smul := by
    rw [(Matrix.ProjGenLinGroup.isOpenQuotientMap_mk (n := ι) (R := ℝ)).prodMap
      IsOpenQuotientMap.id |>.isQuotientMap.continuous_iff]
    have hfun : (fun p : Matrix.ProjGenLinGroup ι ℝ × ℙ ℝ (ι → ℝ) => p.1 • p.2) ∘
        Prod.map (Matrix.ProjGenLinGroup.mk : Matrix.GeneralLinearGroup ι ℝ →
          Matrix.ProjGenLinGroup ι ℝ) id =
        fun p : Matrix.GeneralLinearGroup ι ℝ × ℙ ℝ (ι → ℝ) => p.1 • p.2 := by
      funext p
      obtain ⟨g, x⟩ := p
      induction x using Projectivization.ind with
      | h v hv =>
        simp
    rw [hfun]
    exact continuous_smul

end ContinuousSMul

end Matrix.ProjGenLinGroup

end
