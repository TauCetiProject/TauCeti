/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AutomorphyFactor.Descent
public import TauCeti.Topology.Covering.AutomorphyBundle

/-!
# Fibres of an automorphy quotient with ineffective action

The map from a model fibre to the orbit space of pairs `(y,v)` is injective exactly when
the stabilizer of `y` acts trivially on that fibre. If the base action factors through a
free action, this is precisely the condition for descent of the factor to the acting
quotient group.

When the quotient group acts by deck transformations of a quotient covering, the original
orbit space is then the total space of the vector bundle given by
`IsQuotientCoveringMap.automorphyCore` for the descended factor. Only the quotient group
has to act freely. In particular, a nontrivial kernel in the original group does not
prevent the construction.
-/

public section

open TauCeti.AutomorphicBundles (AutomorphyFactor)

namespace TauCeti

variable {G Q E : Type*} [Group G] [Group Q] [MulAction G E] [MulAction Q E]
  {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (J : AutomorphyFactor G E (F →L[𝕜] F)ˣ)

/-- Passing to orbits preserves distinct vectors over a chosen lift if and only if its
whole point stabilizer acts trivially. This test also applies to nonfree effective actions. -/
theorem injective_automorphyOrbitRel_mk_iff (y : E) :
    Function.Injective (fun v : F ↦ Quotient.mk (automorphyOrbitRel E J) (y, v)) ↔
      ∀ g ∈ MulAction.stabilizer G y, J g y = 1 := by
  constructor
  · intro hinj g hg
    apply Units.ext
    ext v
    rw [Units.val_one, one_apply_eq_self]
    apply Eq.symm
    apply hinj
    exact Quotient.sound ((automorphyOrbitRel_iff J).2
      ⟨g, MulAction.mem_stabilizer_iff.mp hg, rfl⟩)
  · intro h v w hvw
    obtain ⟨g, hg, he⟩ := (automorphyOrbitRel_iff J).1 (Quotient.exact hvw)
    simpa only [h g (MulAction.mem_stabilizer_iff.mpr hg), Units.val_one,
      one_apply_eq_self] using he

variable (q : G →* Q) (hq : Function.Surjective q) (hact : ∀ g (y : E), q g • y = g • y)

include hq in
/-- With a free quotient action, descent to the quotient group is equivalent to
injectivity on every model fibre of the original orbit projection. -/
theorem AutomorphicBundles.AutomorphyFactor.existsUnique_comap_eq_iff_injective
    [IsCancelSMul Q E] :
    (∃! K : AutomorphyFactor Q E (F →L[𝕜] F)ˣ, K.comap q hact = J) ↔
      ∀ y : E, Function.Injective (fun v : F ↦ Quotient.mk (automorphyOrbitRel E J) (y, v)) := by
  rw [J.existsUnique_comap_eq_iff q hq]
  simp only [injective_automorphyOrbitRel_mk_iff, MulAction.mem_stabilizer_iff,
    ← hact, MonoidHom.mem_ker]
  exact ⟨fun h y g hg ↦ h g (IsCancelSMul.right_cancel _ _ y (hg.trans (one_smul Q y).symm)) y,
    fun h g hg y ↦ h y g (by rw [hg, one_smul])⟩

/-- Descending the factor does not change the equivalence relation on the product. -/
@[simp]
theorem automorphyOrbitRel_descend (hker : ∀ g ∈ q.ker, ∀ y, J g y = 1) :
    automorphyOrbitRel E (J.descend q hq hact hker) = automorphyOrbitRel E J := by
  apply Setoid.ext
  intro a b
  simp only [automorphyOrbitRel_iff, hq.exists, hact, AutomorphyFactor.descend_apply]

variable [TopologicalSpace E] (hker : ∀ g ∈ q.ker, ∀ y, J g y = 1)

/-- Continuity of the fibre operators passes to the quotient group. -/
theorem AutomorphicBundles.AutomorphyFactor.continuous_descend
    (hJ : ∀ g, Continuous fun y ↦ (J g y).val) :
    ∀ a, Continuous fun y ↦ (J.descend q hq hact hker a y).val :=
  (J.forall_descend_iff q hq hact hker (fun f ↦ Continuous fun y ↦ (f y).val)).2 hJ

end TauCeti

namespace IsQuotientCoveringMap

variable {G Q E X : Type*} [Group G] [Group Q] [MulAction G E] [MulAction Q E]
  [TopologicalSpace E] [TopologicalSpace X] {p : E → X} (hp : IsQuotientCoveringMap p Q)
  {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (J : AutomorphyFactor G E (F →L[𝕜] F)ˣ) (hJ : ∀ g, Continuous fun y ↦ (J g y).val)
  (q : G →* Q) (hq : Function.Surjective q) (hact : ∀ g (y : E), q g • y = g • y)
  (hker : ∀ g ∈ q.ker, ∀ y, J g y = 1)

/-- The original orbit space, with its quotient topology, is the total space of the
bundle for the descended factor on the covering group. -/
noncomputable def automorphyQuotientHomeomorphDescend :
    Quotient (TauCeti.automorphyOrbitRel E J) ≃ₜ
      (hp.automorphyCore (J.descend q hq hact hker)
        (J.continuous_descend q hq hact hker hJ)).TotalSpace :=
  (Homeomorph.Quotient.congrRight
    (Setoid.ext_iff.1 (TauCeti.automorphyOrbitRel_descend J q hq hact hker).symm)).trans
      (hp.automorphyQuotientHomeomorph _ _)

/-- The comparison uses the original representative, without any change of frame. -/
@[simp]
theorem automorphyQuotientHomeomorphDescend_mk (a : E × F) :
    hp.automorphyQuotientHomeomorphDescend J hJ q hq hact hker (Quotient.mk _ a) =
      hp.automorphyMk (J.descend q hq hact hker) (J.continuous_descend q hq hact hker hJ) a := by
  simp [automorphyQuotientHomeomorphDescend]

end IsQuotientCoveringMap
