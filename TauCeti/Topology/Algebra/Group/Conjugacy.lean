/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Compactness.Compact
public import TauCeti.GroupTheory.Coset.Conjugacy.Orbit
public import TauCeti.GroupTheory.Subgroup.NormalizerOrbit
import TauCeti.Topology.Algebra.Group.Quotient.RightRel
import TauCeti.Topology.Compactness.Compact

/-!
# Conjugacy in topological groups

For a compact Hausdorff topological group, conjugacy is a closed relation on the product.
The binary form allows both elements to vary, as needed when imposing conjugacy conditions
on a family of group elements. It makes the conjugation orbit space Hausdorff, which is the target
of the continuous map from the normalizer orbits on a subgroup. For a subgroup `H` centralizing
`γ`, the orbit map `H x ↦ x⁻¹ γ x` from right cosets into the group is continuous. So if the group
is Hausdorff and conjugation by `t i` contracts some `γ ≠ 1` to `1`, then the classes of `t i`
modulo `H` leave every compact set (`QuotientGroup.tendsto_mk_cocompact_of_tendsto_conj`).

For a subgroup `N`, the conjugates `x⁻¹ g x` may leave every compact set modulo `N` as `x` does.
This holds if `G ⧸ N` is compact (`QuotientGroup.tendsto_mk_conj_cocompact_of_compactSpace`), and it
follows from the locally uniform statement in which `g` varies as well
(`QuotientGroup.tendsto_mk_conj_cocompact_of_tendsto_prod`). The locally uniform statement passes
from `g` to `g⁻¹` if `N` is normal
(`QuotientGroup.tendsto_mk_conj_cocompact_nhds_inv_of_tendsto_prod`).

Conjugation by an element of the normalizer of a subgroup `H` is a continuous automorphism of `H`
(`Subgroup.normalizerConj`), for any group whose multiplication is separately continuous.
In such a group a conjugate `g H g⁻¹` of a closed, respectively preconnected, subgroup is again
closed, respectively preconnected (`Subgroup.isClosed_map_conj`,
`Subgroup.isPreconnected_map_conj`). In a topological group the action of the normalizer of `H` on
`H` by conjugation is jointly continuous (`Subgroup.instContinuousSMulNormalizer`).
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

open Filter Function Topology

namespace QuotientGroup

variable {G : Type*} [Group G] [TopologicalSpace G] {N : Subgroup G} {g : G}

/-- If `G ⧸ N` is compact, then `x⁻¹ g x` tends to infinity in `G ⧸ N` when `x` does, for every `g`:
nothing tends to infinity in a compact space. -/
theorem tendsto_mk_conj_cocompact_of_compactSpace [CompactSpace (G ⧸ N)] (g : G) :
    Tendsto (fun x : G ↦ ((x⁻¹ * g * x : G) : G ⧸ N))
      (comap ((↑) : G → G ⧸ N) (cocompact (G ⧸ N))) (cocompact (G ⧸ N)) := by
  simp

/-- If `x⁻¹ h x` tends to infinity in `G ⧸ N` when `h` tends to `g` and `x` tends to infinity in
`G ⧸ N`, then `x⁻¹ g x` tends to infinity when `x` does. -/
theorem tendsto_mk_conj_cocompact_of_tendsto_prod
    (hg : Tendsto (fun p : G × G ↦ ((p.2⁻¹ * p.1 * p.2 : G) : G ⧸ N))
      (𝓝 g ×ˢ comap (↑) (cocompact (G ⧸ N))) (cocompact (G ⧸ N))) :
    Tendsto (fun x : G ↦ ((x⁻¹ * g * x : G) : G ⧸ N))
      (comap ((↑) : G → G ⧸ N) (cocompact (G ⧸ N))) (cocompact (G ⧸ N)) :=
  hg.comp (tendsto_const_nhds.prodMk tendsto_id)

/-- If `x⁻¹ h x` tends to infinity in `G ⧸ N` when `h` tends to `g` and `x` tends to infinity in
`G ⧸ N`, then the same holds for `g⁻¹` in place of `g`. -/
theorem tendsto_mk_conj_cocompact_nhds_inv_of_tendsto_prod [N.Normal] [ContinuousInv G]
    (hg : Tendsto (fun p : G × G ↦ ((p.2⁻¹ * p.1 * p.2 : G) : G ⧸ N))
      (𝓝 g ×ˢ comap (↑) (cocompact (G ⧸ N))) (cocompact (G ⧸ N))) :
    Tendsto (fun p : G × G ↦ ((p.2⁻¹ * p.1 * p.2 : G) : G ⧸ N))
      (𝓝 g⁻¹ ×ˢ comap (↑) (cocompact (G ⧸ N))) (cocompact (G ⧸ N)) := by
  have : ContinuousInv (G ⧸ N) := ⟨(isQuotientMap_mk N).continuous_iff.2 <|
    (continuous_mk.comp (continuous_inv (G := G))).congr fun x ↦ mk_inv N x⟩
  have h : Tendsto (fun h : G ↦ h⁻¹) (𝓝 g⁻¹) (𝓝 g) := by
    simpa using (continuous_inv (G := G)).tendsto g⁻¹
  refine ((Homeomorph.inv (G ⧸ N)).isClosedEmbedding.tendsto_cocompact.comp
    (hg.comp (h.prodMap tendsto_id))).congr fun p ↦ ?_
  simp [mul_assoc]

end QuotientGroup

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The orbit map on right cosets is continuous for the quotient topology. -/
@[fun_prop]
theorem continuous_conjugacyOrbitMap [ContinuousMul G] [ContinuousInv G]
    {H : Subgroup G} {γ : G} (hH : H ≤ centralizer {γ}) : Continuous (H.conjugacyOrbitMap hH) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  simp only [Function.comp_def, Quotient.mk', conjugacyOrbitMap_mk]
  fun_prop

/-- **Elements that contract a nontrivial element leave every compact set modulo its centralizer.**
Let `G` be a Hausdorff topological group, `u ≠ 1` and `Z` a subgroup of the centralizer of `u`, for
instance the centre of `G`. If `t i * u * (t i)⁻¹` tends to `1`, then the classes of `t i` in
`G ⧸ Z` leave every compact set. -/
theorem _root_.QuotientGroup.tendsto_mk_cocompact_of_tendsto_conj {ι : Type*} [IsTopologicalGroup G]
    [T2Space G] {Z : Subgroup G} {u : G} (hZ : Z ≤ centralizer {u}) (hu : u ≠ 1) {f : Filter ι}
    {t : ι → G} (ht : Tendsto (fun i ↦ t i * u * (t i)⁻¹) f (𝓝 1)) :
    Tendsto (fun i ↦ (t i : G ⧸ Z)) f (cocompact (G ⧸ Z)) := by
  -- Conjugating `u` is a continuous function on `G ⧸ Z`, and it does not take the value `1`.
  let φ : G ⧸ Z → G :=
    Z.conjugacyOrbitMap hZ ∘ (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel Z).symm
  have hφ : Continuous φ := (continuous_conjugacyOrbitMap hZ).comp (Homeomorph.continuous _)
  have hφ_mk (g : G) : φ g = g * u * g⁻¹ := by simp [φ]
  refine hφ.tendsto_cocompact_of_tendsto_comp (y := 1) ?_ (by simpa only [comp_def, hφ_mk] using ht)
  rintro ⟨x, hx⟩
  induction x using QuotientGroup.induction_on with | _ g
  exact hu (conj_eq_one_iff.1 ((hφ_mk g).symm.trans hx))

/-- A continuous family of conjugations acts continuously on each element of a normal subgroup. -/
theorem continuous_conjNormal_comp {E X : Type*} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [TopologicalSpace X] (K : Subgroup E) [K.Normal]
    (f : X → E) (hf : Continuous f) (k : K) :
    Continuous fun x ↦ (MulAut.conjNormal : E →* MulAut K) (f x) k := by
  apply continuous_induced_rng.2
  simpa only [Function.comp_def, MulAut.conjNormal_apply] using
    (IsTopologicalGroup.continuous_conj' (k : E)).comp hf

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

@[simp]
theorem coe_normalizerConj_symm_apply (H : Subgroup G) (g : normalizer (H : Set G)) (h : H) :
    ((H.normalizerConj g).symm h : G) = g⁻¹ * h * g :=
  H.normalizerMonoidHom_apply_symm_apply_coe g h

/-- The image in `G` of `U ≤ H` under conjugation by an element `g` of the normalizer of `H` is the
conjugate `g U g⁻¹` of the image of `U`. -/
theorem map_subtype_map_normalizerConj (H : Subgroup G) (g : normalizer (H : Set G))
    (U : Subgroup H) :
    (U.map (H.normalizerConj g).toMulEquiv.toMonoidHom).map H.subtype =
      (U.map H.subtype).map (MulAut.conj (g : G)).toMonoidHom := by
  rw [map_map, map_map]
  exact congrArg U.map (MonoidHom.ext fun u ↦ H.coe_normalizerConj_apply g u)

@[simp]
theorem normalizerConj_one (H : Subgroup G) : H.normalizerConj 1 = ContinuousMulEquiv.refl H :=
  ContinuousMulEquiv.ext fun h ↦ by
    simp [normalizerConj, map_one H.normalizerMonoidHom]

/-- Conjugation by `a * b` is conjugation by `b` followed by conjugation by `a`. -/
theorem normalizerConj_mul (H : Subgroup G) (a b : normalizer (H : Set G)) :
    H.normalizerConj (a * b) = (H.normalizerConj b).trans (H.normalizerConj a) :=
  ContinuousMulEquiv.ext fun h ↦ by
    simp [normalizerConj, map_mul H.normalizerMonoidHom]

/-- The conjugation action of the normalizer of `H` on `H` is given by `Subgroup.normalizerConj`. -/
theorem smul_eq_normalizerConj (H : Subgroup G) (g : normalizer (H : Set G)) (h : H) :
    g • h = H.normalizerConj g h :=
  -- by definition of Mathlib's action, `g • h` is `g * h * g⁻¹`
  Subtype.ext (H.coe_normalizerConj_apply g h).symm

omit [SeparatelyContinuousMul G] in
/-- In a topological group, the conjugation action of the normalizer of `H` on `H` is jointly
continuous. -/
instance instContinuousSMulNormalizer [IsTopologicalGroup G] (H : Subgroup G) :
    ContinuousSMul (normalizer (H : Set G)) H where
  continuous_smul := by
    refine continuous_induced_rng.2 ?_
    simp only [Function.comp_def, smul_eq_normalizerConj, coe_normalizerConj_apply, coe_inv]
    fun_prop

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
