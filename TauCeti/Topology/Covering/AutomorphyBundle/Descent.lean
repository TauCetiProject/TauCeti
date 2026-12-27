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

section Monoid

variable {G Q E : Type*} [Group G] [Monoid Q] [MulAction G E] [MulAction Q E]
  {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (J : AutomorphyFactor G E (F →L[𝕜] F)ˣ)
  {H : Type*} [Monoid H] (K : AutomorphyFactor G E Hˣ)
  (q : G →* Q) (hq : Function.Surjective q) (hact : ∀ g (y : E), q g • y = g • y)

include hq in
/-- With a free quotient action, descent to the quotient is equivalent to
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

/-- Continuity of the underlying values of a unit-valued factor passes to the quotient. -/
theorem AutomorphicBundles.AutomorphyFactor.continuous_descend [TopologicalSpace E]
    [TopologicalSpace H] (hker : ∀ g ∈ q.ker, ∀ y, K g y = 1)
    (hK : ∀ g, Continuous fun y ↦ (K g y).val) :
    ∀ a, Continuous fun y ↦ (K.descend q hq hact hker a y).val :=
  (K.forall_descend_iff q hq hact hker (fun f ↦ Continuous fun y ↦ (f y).val)).2 hK

end Monoid

variable {G Q E : Type*} [Group G] [Group Q] [MulAction G E] [MulAction Q E]
  {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (J : AutomorphyFactor G E (F →L[𝕜] F)ˣ)
  (q : G →* Q) (hq : Function.Surjective q) (hact : ∀ g (y : E), q g • y = g • y)

/-- Descending the factor does not change the equivalence relation on the product. -/
@[simp]
theorem automorphyOrbitRel_descend (hker : ∀ g ∈ q.ker, ∀ y, J g y = 1) :
    automorphyOrbitRel E (J.descend q hq hact hker) = automorphyOrbitRel E J := by
  apply Setoid.ext
  intro a b
  simp only [automorphyOrbitRel_iff, hq.exists, hact, AutomorphyFactor.descend_apply]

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
