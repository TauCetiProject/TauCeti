/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.Compact
public import TauCeti.GroupTheory.Coset.Conjugacy.Orbit
public import TauCeti.GroupTheory.Subgroup.NormalizerOrbit
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

/-!
# Conjugacy in topological groups

For a compact Hausdorff topological group, conjugacy is a closed relation on the product.
The binary form allows both elements to vary, as needed when imposing conjugacy conditions
on a family of group elements. It makes the conjugation orbit space Hausdorff, which is the target
of the continuous map from the normalizer orbits on a subgroup. For a subgroup `H` centralizing
`γ`, the orbit map `H x ↦ x⁻¹ γ x` from right cosets into the group is continuous.

Conjugation by an element of the normalizer of a subgroup `H` is a continuous automorphism of `H`
(`Subgroup.normalizerConj`), for any group whose multiplication is separately continuous.
In such a group a conjugate `g H g⁻¹` of a closed, respectively preconnected, subgroup is again
closed, respectively preconnected (`Subgroup.isClosed_map_conj`,
`Subgroup.isPreconnected_map_conj`).
-/

public section

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

/-- In a compact Hausdorff topological group, the set of conjugate pairs is closed. -/
theorem isClosed_isConj_prod : IsClosed {q : G × G | IsConj q.1 q.2} := by
  have h : {q : G × G | IsConj q.1 q.2} = Set.range fun p : G × G ↦ (p.2, p.1 * p.2 * p.1⁻¹) := by
    ext ⟨a, b⟩
    simp [isConj_iff]
  rw [h]
  exact (isCompact_range (continuous_snd.prodMk IsTopologicalGroup.continuous_conj_prod)).isClosed

/-- The space of conjugacy classes of a compact Hausdorff topological group, with the quotient
topology, is Hausdorff. -/
instance : T2Space (MulAction.orbitRel.Quotient (ConjAct G) G) := by
  rw [t2Space_iff_of_isOpenQuotientMap MulAction.isOpenQuotientMap_quotientMk]
  simpa only [ConjAct.mk_eq_mk_iff_isConj] using isClosed_isConj_prod (G := G)

end TauCeti

/-- The map from `N(H)`-orbits on `H` to conjugation orbits on `G` is continuous for the quotient
topologies. -/
theorem Subgroup.continuous_normalizerOrbitMap {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) : Continuous H.normalizerOrbitMap := by
  refine isQuotientMap_quotient_mk'.continuous_iff.mpr ?_
  have h : Continuous fun t : H ↦
      (Quotient.mk'' (t : G) : MulAction.orbitRel.Quotient (ConjAct G) G) :=
    continuous_quot_mk.comp continuous_subtypeVal
  exact h.congr fun t ↦ (H.normalizerOrbitMap_mk t).symm

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The orbit map on right cosets is continuous for the quotient topology. -/
@[fun_prop]
theorem continuous_conjugacyOrbitMap [ContinuousMul G] [ContinuousInv G]
    {H : Subgroup G} {γ : G} (hH : H ≤ centralizer {γ}) : Continuous (H.conjugacyOrbitMap hH) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  simp only [Function.comp_def, Quotient.mk', conjugacyOrbitMap_mk]
  fun_prop

variable [SeparatelyContinuousMul G]

/-- Conjugation by an element of the normalizer of `H` is continuous on `H`. -/
theorem continuous_normalizerMonoidHom (H : Subgroup G) (g : normalizer (H : Set G)) :
    Continuous (H.normalizerMonoidHom g) := by
  refine continuous_induced_rng.2 ?_
  simpa only [Function.comp_def, normalizerMonoidHom_apply_apply_coe] using
    (IsTopologicalGroup.continuous_conj (g : G)).comp continuous_subtypeVal

/-- Conjugation `h ↦ g * h * g⁻¹` by an element `g` of the normalizer of `H`, as a continuous
automorphism of `H` with the subspace topology. Its underlying automorphism is
`H.normalizerMonoidHom g` (`Subgroup.toMulEquiv_normalizerConj`). -/
def normalizerConj (H : Subgroup G) (g : normalizer (H : Set G)) : H ≃ₜ* H where
  toMulEquiv := H.normalizerMonoidHom g
  continuous_toFun := H.continuous_normalizerMonoidHom g
  continuous_invFun := by
    simpa [MulAut.inv_def] using H.continuous_normalizerMonoidHom g⁻¹

theorem toMulEquiv_normalizerConj (H : Subgroup G) (g : normalizer (H : Set G)) :
    (H.normalizerConj g).toMulEquiv = H.normalizerMonoidHom g :=
  (rfl)

@[simp]
theorem coe_normalizerConj_apply (H : Subgroup G) (g : normalizer (H : Set G)) (h : H) :
    (H.normalizerConj g h : G) = g * h * g⁻¹ :=
  H.normalizerMonoidHom_apply_apply_coe g h

/-- Under the inclusion of a subgroup, iterates of conjugation by a normalizer element
agree with the iterates in the ambient group. -/
theorem iterate_normalizerConj {H : Subgroup G} (s : Subgroup.normalizer (H : Set G))
    (n : ℕ) (v : H) : ((H.normalizerConj s)^[n] v : G) =
      (TauCeti.ContinuousAut.conj (s : G))^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Subgroup.coe_normalizerConj_apply, ih, TauCeti.ContinuousAut.conj_apply, Subgroup.coe_inv]

@[simp]
theorem coe_normalizerConj_symm_apply (H : Subgroup G) (g : normalizer (H : Set G)) (h : H) :
    ((H.normalizerConj g).symm h : G) = g⁻¹ * h * g :=
  H.normalizerMonoidHom_apply_symm_apply_coe g h

@[simp]
theorem normalizerConj_one (H : Subgroup G) : H.normalizerConj 1 = ContinuousMulEquiv.refl H :=
  ContinuousMulEquiv.ext fun h ↦ by
    simp [normalizerConj, map_one H.normalizerMonoidHom]

/-- Conjugation by `a * b` is conjugation by `b` followed by conjugation by `a`. -/
theorem normalizerConj_mul (H : Subgroup G) (a b : normalizer (H : Set G)) :
    H.normalizerConj (a * b) = (H.normalizerConj b).trans (H.normalizerConj a) :=
  ContinuousMulEquiv.ext fun h ↦ by
    simp [normalizerConj, map_mul H.normalizerMonoidHom]

/-- A conjugate `g H g⁻¹` of a closed subgroup is closed. -/
theorem isClosed_map_conj {H : Subgroup G} (hH : IsClosed (H : Set G)) (g : G) :
    IsClosed (H.map (MulAut.conj g).toMonoidHom : Set G) := by
  rw [map_equiv_eq_comap_symm', coe_comap, ← MulAut.inv_def, ← map_inv]
  exact hH.preimage (IsTopologicalGroup.continuous_conj g⁻¹)

/-- A conjugate `g H g⁻¹` of a preconnected subgroup is preconnected. -/
theorem isPreconnected_map_conj {H : Subgroup G} (hH : IsPreconnected (H : Set G)) (g : G) :
    IsPreconnected (H.map (MulAut.conj g).toMonoidHom : Set G) := by
  rw [coe_map]
  exact hH.image _ (IsTopologicalGroup.continuous_conj g).continuousOn

end Subgroup
