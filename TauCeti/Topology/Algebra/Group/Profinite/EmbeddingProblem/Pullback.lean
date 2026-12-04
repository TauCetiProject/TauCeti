/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.Generation.Basic

public import TauCeti.GroupTheory.GroupExtension.Of.Surjective
public import TauCeti.GroupTheory.GroupExtension.Pullback
public import TauCeti.Topology.Algebra.Group.Profinite.EmbeddingProblem.Basic
public import TauCeti.Topology.Algebra.GroupExtension.Profinite

/-!
# The pullback extension of a finite embedding problem

For a finite embedding problem `G → Q ← E`, the pullback consists of pairs `(g, e)` with
`π g = α e`. Its projection to `G` is an extension by `ker α`. A continuous splitting of this
extension is equivalent to a solution of the embedding problem.

When `ker α` is abelian, conjugation descends to an action of `Q` on the kernel. Restricting
along `π` gives the coefficient action of `G` induced by the pullback extension.
-/

public section

open scoped IsMulCommutative

namespace TauCeti.FiniteEmbeddingProblem

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (P : FiniteEmbeddingProblem.{u, v, w} G)

/-- The subgroup of compatible pairs in an embedding problem: the fibre product of `π` and `α`,
`GroupExtension.pullbackSubgroup` for the extension `GroupExtension.ofSurjective P.α_surjective`. -/
def pullback : Subgroup (G × P.E) :=
  (GroupExtension.ofSurjective P.α_surjective).pullbackSubgroup P.π

@[simp]
theorem mem_pullback (x : G × P.E) : x ∈ P.pullback ↔ P.π x.1 = P.α x.2 := by
  rw [pullback, GroupExtension.mem_pullbackSubgroup, GroupExtension.ofSurjective_rightHom]

/-- The abstract extension of `G` by `ker α` obtained by pullback along `π`: the pullback
`GroupExtension.pullback` of `GroupExtension.ofSurjective P.α_surjective` along `π`. -/
def pullbackGroupExtension : GroupExtension P.α.ker P.pullback G :=
  (GroupExtension.ofSurjective P.α_surjective).pullback P.π

@[simp]
theorem pullbackGroupExtension_rightHom_apply (x : P.pullback) :
    P.pullbackGroupExtension.rightHom x = x.val.1 :=
  GroupExtension.pullback_rightHom_apply _ _ x

@[simp]
theorem pullbackGroupExtension_inl (n : P.α.ker) :
    (P.pullbackGroupExtension.inl n : G × P.E) = ((1 : G), (n : P.E)) := by
  change (((GroupExtension.ofSurjective P.α_surjective).pullback P.π).inl n : G × P.E) = _
  rw [GroupExtension.coe_pullback_inl, GroupExtension.ofSurjective_inl,
    Subgroup.coe_subtype]

/-- Conjugation in the pullback acts on its kernel through the second coordinate. -/
theorem coe_pullbackGroupExtension_conjAct (x : P.pullback) (n : P.α.ker) :
    (P.pullbackGroupExtension.conjAct x n : P.E) = x.val.2 * n * x.val.2⁻¹ := by
  have h := congrArg (fun y : P.pullback ↦ (y : G × P.E).2)
    (P.pullbackGroupExtension.inl_conjAct_comm (e := x) (n := n))
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, Prod.snd_mul, Prod.snd_inv,
    pullbackGroupExtension_inl] using h

/-- The quotient map of an embedding problem is continuous for any topology on `Q`. -/
theorem continuous_π [TopologicalSpace P.Q] : Continuous P.π :=
  P.π.continuous_of_isOpen_ker P.isOpen_ker_π

section Topology

variable [TopologicalSpace P.E]

theorem continuous_pullbackGroupExtension_rightHom :
    Continuous P.pullbackGroupExtension.rightHom :=
  (continuous_fst.comp continuous_subtypeVal).congr fun x ↦
    (P.pullbackGroupExtension_rightHom_apply x).symm

theorem continuous_pullbackGroupExtension_inl : Continuous P.pullbackGroupExtension.inl := by
  apply continuous_induced_rng.mpr
  simpa only [Function.comp_def, pullbackGroupExtension_inl] using
    (continuous_const.prodMk continuous_subtypeVal :
      Continuous fun n : P.α.ker ↦ ((1 : G), (n : P.E)))

variable [DiscreteTopology P.E]

/-- For a discrete target, the open-kernel definition of a solution is continuity. -/
theorem isSolution_iff_continuous (β : G →* P.E) :
    P.IsSolution β ↔ Continuous β ∧ P.α.comp β = P.π := by
  rw [isSolution_iff]
  apply and_congr_left'
  exact ⟨β.continuous_of_isOpen_ker, fun h ↦ h.isOpen_preimage {1} (isOpen_discrete _)⟩

/-- Continuous splittings of the pullback exist exactly when the embedding problem has a
solution. The solution is not required to be surjective. -/
theorem exists_splitting_iff_hasSolution :
    (∃ s : P.pullbackGroupExtension.Splitting, Continuous ⇑s) ↔
      ∃ β : G →* P.E, P.IsSolution β := by
  -- Splittings of the pullback are the lifts of `π` through `α`
  -- (`GroupExtension.pullbackSplittingEquiv`); continuity matches on both sides.
  let e := (GroupExtension.ofSurjective P.α_surjective).pullbackSplittingEquiv P.π
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨e s, (P.isSolution_iff_continuous _).2 ⟨?_, ?_⟩⟩
    · exact (continuous_snd.comp (continuous_subtypeVal.comp hs)).congr fun g ↦
        (GroupExtension.coe_pullbackSplittingEquiv_apply _ _ s g).symm
    · simpa only [GroupExtension.ofSurjective_rightHom] using (e s).property
  · rintro ⟨β, hβ⟩
    obtain ⟨hβc, hβπ⟩ := (P.isSolution_iff_continuous β).1 hβ
    refine ⟨e.symm ⟨β, by rwa [GroupExtension.ofSurjective_rightHom]⟩, ?_⟩
    refine continuous_induced_rng.2 ((continuous_id.prodMk hβc).congr fun g ↦ ?_)
    rw [Function.comp_apply, id_eq]
    exact (GroupExtension.coe_pullbackSplittingEquiv_symm_apply _ P.π ⟨β, _⟩ g).symm

variable [TopologicalSpace P.Q] [DiscreteTopology P.Q]

/-- The compatible-pair subgroup is closed in `G × E`. -/
theorem isClosed_pullback : IsClosed (P.pullback : Set (G × P.E)) := by
  rw [show (P.pullback : Set (G × P.E)) = {x | P.π x.1 = P.α x.2} from Set.ext P.mem_pullback]
  exact isClosed_eq (P.continuous_π.comp continuous_fst)
    ((continuous_of_discreteTopology : Continuous P.α).comp continuous_snd)

/-- Over a compact base the pullback group is compact. -/
theorem compactSpace_pullback [CompactSpace G] : CompactSpace P.pullback :=
  isCompact_iff_compactSpace.mp P.isClosed_pullback.isCompact

end Topology

/-- An abelian kernel is a commutative subgroup, so the scoped `IsMulCommutative` instances
equip it with its bundled commutative group structure. -/
theorem isMulCommutative_ker
    (hcomm : ∀ x ∈ P.α.ker, ∀ y ∈ P.α.ker, x * y = y * x) : IsMulCommutative P.α.ker :=
  ⟨⟨fun x y ↦ Subtype.ext (hcomm x x.property y y.property)⟩⟩

section Abelian

variable (hcomm : ∀ x ∈ P.α.ker, ∀ y ∈ P.α.ker, x * y = y * x)

/-- Conjugation on the abelian kernel descends to the finite quotient `Q`. -/
noncomputable def kernelConj : P.Q →* MulAut P.α.ker := by
  haveI := P.isMulCommutative_ker hcomm
  exact GroupExtension.conjActOfSection
    (GroupExtension.ofSurjective P.α_surjective).surjInvRightHom

/-- The action of the image of `e` is conjugation by `e`. -/
theorem coe_kernelConj (e : P.E) (n : P.α.ker) :
    (P.kernelConj hcomm (P.α e) n : P.E) = e * n * e⁻¹ := by
  have := P.isMulCommutative_ker hcomm
  let S := GroupExtension.ofSurjective P.α_surjective
  have he : S.rightHom (S.surjInvRightHom (P.α e)) = S.rightHom e := by
    simpa only [S, GroupExtension.ofSurjective_rightHom] using
      S.surjInvRightHom.rightHom_section (P.α e)
  unfold kernelConj
  rw [GroupExtension.conjActOfSection_apply,
    GroupExtension.conjAct_eq_of_rightHom_eq he]
  simpa only [S, GroupExtension.ofSurjective_inl, Subgroup.coe_subtype] using
    S.inl_conjAct_comm (e := e) (n := n)

/-- The action on the kernel obtained by restricting conjugation along `π`. -/
@[instance_reducible]
noncomputable def kernelAction : MulDistribMulAction G P.α.ker :=
  MulDistribMulAction.compHom P.α.ker ((P.kernelConj hcomm).comp P.π)

/-- The kernel action evaluates the quotient action at `π g`. -/
theorem kernelAction_smul (g : G) (n : P.α.ker) :
    letI := P.kernelAction hcomm
    g • n = P.kernelConj hcomm (P.π g) n :=
  (rfl)

/-- The pullback extension induces the restricted conjugation action on its kernel. -/
theorem pullbackGroupExtension_inducesAction :
    letI := P.kernelAction hcomm
    GroupExtension.InducesAction P.pullbackGroupExtension := by
  have := P.isMulCommutative_ker hcomm
  let := P.kernelAction hcomm
  let σ := P.pullbackGroupExtension.surjInvRightHom
  apply (GroupExtension.inducesAction_iff_conjActOfSection_eq σ).mpr
  ext g n
  rw [GroupExtension.conjActOfSection_apply, coe_pullbackGroupExtension_conjAct,
    MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply, kernelAction_smul]
  have hg : P.α (σ g).val.2 = P.π g := by
    rw [← (P.mem_pullback _).mp (σ g).property]
    congr 1
    exact (P.pullbackGroupExtension_rightHom_apply _).symm.trans (σ.rightHom_section g)
  rw [← hg, coe_kernelConj]

variable [TopologicalSpace P.E] [DiscreteTopology P.E]
  [TopologicalSpace P.Q] [DiscreteTopology P.Q]

/-- The kernel action is continuous because it factors through the finite discrete quotient. -/
theorem continuousSMul_kernelAction :
    letI := P.kernelAction hcomm
    ContinuousSMul G P.α.ker := by
  let := P.kernelAction hcomm
  constructor
  refine ((continuous_of_discreteTopology :
    Continuous fun x : P.Q × P.α.ker ↦ P.kernelConj hcomm x.1 x.2).comp
    ((P.continuous_π.comp continuous_fst).prodMk continuous_snd)).congr fun x ↦ ?_
  exact (P.kernelAction_smul hcomm x.1 x.2).symm

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The profinite pullback extension of an embedding problem with abelian kernel, equipped with
the conjugation action restricted along `π`. -/
noncomputable abbrev pullbackExtension :
    haveI := P.isMulCommutative_ker hcomm
    letI := P.kernelAction hcomm
    ProfiniteGroupExtension G P.α.ker := by
  haveI := P.isMulCommutative_ker hcomm
  letI := P.kernelAction hcomm
  letI := P.compactSpace_pullback
  exact
    { E := P.pullback
      toGroupExtension := P.pullbackGroupExtension
      continuous_inl := P.continuous_pullbackGroupExtension_inl
      continuous_rightHom := P.continuous_pullbackGroupExtension_rightHom
      inducesAction := P.pullbackGroupExtension_inducesAction hcomm }

end Abelian

end TauCeti.FiniteEmbeddingProblem
