/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.ConstMulAction
public import TauCeti.Topology.Algebra.GroupAction.ConnectedComponents
public import TauCeti.Topology.Covering.BalancedProduct.OrbitDecomposition
import TauCeti.Data.Setoid.Basic
import TauCeti.Topology.Homeomorph.Quotient
import TauCeti.Topology.Homeomorph.Sigma

/-!
# The connected components of a balanced product

Let a group `G` act by homeomorphisms on a space `E` whose connected components are open, and let
`A` be a discrete `G`-set. This file decomposes the balanced product `E ×_G A` into its connected
components. The set of components is described more generally, if `π₀(E) ×_G A` is totally
disconnected.

For a component `c` of `E` and a label `a`, let `Γ` be the stabilizer of `c` in the stabilizer `G_a`
of `a`. The map `[e] ↦ [e, a]` identifies `Γ\c` with a connected component of `E ×_G A`, and every
component is of this form. So the set of components is the balanced product `π₀(E) ×_G A`, and
`E ×_G A` is the disjoint union of the `Γ_i\(c i)` for representatives `(c i, a i)` of its elements.

This refines the decomposition of `E ×_G A` into the pieces `G_a\E`
(`TauCeti.BalancedProduct.stabilizerHomeomorph`), which are disconnected in general.

## Main definitions

* `TauCeti.BalancedProduct.componentClass`: the projection `E ×_G A → π₀(E) ×_G A`.
* `TauCeti.BalancedProduct.componentMap c a`: the map `Γ\c → E ×_G A`, `[e] ↦ [e, a]`.
* `TauCeti.BalancedProduct.componentHomeomorph`: change of representatives, the homeomorphism
  `Γ\c ≃ Γ'\(g c)`, `[e] ↦ [g e]`, between the quotients for `(c, a)` and for `(g c, g a)`.
* `TauCeti.BalancedProduct.connectedComponentsEquiv`: the bijection `π₀(E ×_G A) ≃ π₀(E) ×_G A`.
* `TauCeti.BalancedProduct.sigmaComponentHomeomorph`: the decomposition of `E ×_G A` into connected
  components, for representatives `(c i, a i)`.

## Main results

* `TauCeti.BalancedProduct.range_componentMap`: the image of `Γ\c` is a fibre of `componentClass`.
* `TauCeti.BalancedProduct.componentMap_injective`: the map `Γ\c → E ×_G A` is injective.
* `TauCeti.BalancedProduct.isOpenEmbedding_componentMap` and
  `TauCeti.BalancedProduct.range_componentMap_coe`: `Γ\c` is an open subspace of `E ×_G A` if `c` is
  open and `A` is discrete, and its image is a connected component if `π₀(E) ×_G A` is totally
  disconnected.
* `TauCeti.BalancedProduct.finite_connectedComponents`: if `E` has finitely many components and `A`
  has finitely many orbits, `E ×_G A` has finitely many components.
* `TauCeti.BalancedProduct.componentClass_eq_componentClass_iff`: two points lie in the same
  component exactly when they have the same class in `π₀(E) ×_G A`.
* `TauCeti.BalancedProduct.connectedComponentsEquivOrbitRelQuotient`: if `E` is connected and the
  orbit space of `A` is totally disconnected, for instance if `A` is discrete, the connected
  components of `E ×_G A` are the orbits of `G` on `A`. The component of `[e, a]` is the image of
  `G_a\E` (`TauCeti.BalancedProduct.range_orbitRelQuotientStabilizerMap_eq_connectedComponent`),
  the set of all `[e', a]` (`TauCeti.BalancedProduct.connectedComponent_mk`).
-/

public section

open MulAction Set Topology

namespace TauCeti.BalancedProduct

noncomputable section

variable {G E A : Type*} [Group G] [MulAction G E] [MulAction G A] [TopologicalSpace E]
  [ContinuousConstSMul G E]

/-! ### The class of a component -/

/-- The projection `E ×_G A → π₀(E) ×_G A` sending `[e, a]` to the class of the connected component
of `e` and the label `a`. -/
def componentClass : BalancedProduct G E A → BalancedProduct G (ConnectedComponents E) A :=
  (MulActionHom.prodMap (σ := id)
    ⟨ConnectedComponents.mk, fun (g : G) (e : E) ↦ (ConnectedComponents.smul_mk g e).symm⟩
    (.id G)).orbitRelQuotientMap

/-- The class of `[e, a]` is that of the component of `e` and the label `a`. -/
@[simp]
theorem componentClass_mk (e : E) (a : A) :
    componentClass (mk G e a) = mk G (e : ConnectedComponents E) a :=
  MulActionHom.orbitRelQuotientMap_mk _ (e, a)

/-- Every class `[c, a]` is attained. -/
theorem componentClass_surjective :
    Function.Surjective (componentClass : BalancedProduct G E A → _) :=
  MulActionHom.orbitRelQuotientMap_surjective _ <|
    ConnectedComponents.surjective_coe.prodMap Function.surjective_id

/-- The class of a component is natural in the labels. -/
@[simp]
theorem componentClass_mapRight {B : Type*} [MulAction G B] (f : A → B)
    (hf : ∀ (g : G) a, f (g • a) = g • f a) (z : BalancedProduct G E A) :
    componentClass (mapRight f hf z) = mapRight f hf (componentClass z) := by
  induction z using ind with | h e a
  simp only [mapRight_mk, componentClass_mk]

/-! ### The quotient of a component by its stabilizer -/

/-- For a connected component `c` of `E` and a label `a`, the map `Γ\c → E ×_G A`, `[e] ↦ [e, a]`,
where `Γ` is the stabilizer of `c` in the stabilizer of `a`. -/
def componentMap (c : ConnectedComponents E) (a : A) :
    orbitRel.Quotient (stabilizer (stabilizer G a) c) (c.toSubMulAction (stabilizer G a)) →
      BalancedProduct G E A :=
  TauCeti.MulAction.orbitRelQuotientStabilizerMap a ∘
    (c.toSubMulAction (stabilizer G a)).orbitRelQuotientMap

/-- The map `Γ\c → E ×_G A` sends the orbit of `e` to `[e, a]`. -/
@[simp]
theorem componentMap_mk (c : ConnectedComponents E) (a : A)
    (e : c.toSubMulAction (stabilizer G a)) :
    componentMap c a (Quotient.mk _ e) = mk G (e : E) a := by
  rw [componentMap, Function.comp_apply, SubMulAction.orbitRelQuotientMap_mk]
  exact TauCeti.MulAction.orbitRelQuotientStabilizerMap_mk a (e : E)

/-- The map `Γ\c → E ×_G A` is injective. -/
theorem componentMap_injective (c : ConnectedComponents E) (a : A) :
    Function.Injective (componentMap (G := G) c a) :=
  (TauCeti.MulAction.orbitRelQuotientStabilizerMap_injective a).comp
    c.orbitRelQuotientMap_toSubMulAction_injective

/-- The image of `Γ\c` in `E ×_G A` is the fibre over the class `[c, a]`. -/
theorem range_componentMap (c : ConnectedComponents E) (a : A) :
    range (componentMap (G := G) c a) = componentClass ⁻¹' {mk G c a} := by
  ext z
  induction z using ind with | h e b
  rw [mem_preimage, componentClass_mk, mem_singleton_iff]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
    rw [componentMap_mk] at hy
    rw [← componentClass_mk, ← hy, componentClass_mk,
      ConnectedComponents.mem_toSubMulAction.1 x.property]
  · intro h
    obtain ⟨g, hg, rfl⟩ := mk_eq_mk_iff.1 h
    refine ⟨Quotient.mk _ ⟨g⁻¹ • e, ?_⟩, ?_⟩
    · rw [ConnectedComponents.mem_toSubMulAction, ← ConnectedComponents.smul_mk, ← hg,
        inv_smul_smul]
    · rw [componentMap_mk, mk_smul_right]

/-! ### Change of representatives -/

section ChangeOfRepresentatives

variable {c d : ConnectedComponents E} {a b : A} {g : G}

/-- **Change of representatives.** If `(d, b) = (g c, g a)`, translation by `g` is a homeomorphism
`Γ\c ≃ Γ'\d`, `[e] ↦ [g e]`, where `Γ` and `Γ'` are the stabilizers of `c` and `d` in the
stabilizers of `a` and `b`. -/
def componentHomeomorph (g : G) (hd : d = g • c) (hb : b = g • a) :
    orbitRel.Quotient (stabilizer (stabilizer G a) c) (c.toSubMulAction (stabilizer G a)) ≃ₜ
      orbitRel.Quotient (stabilizer (stabilizer G b) d) (d.toSubMulAction (stabilizer G b)) :=
  Homeomorph.Quotient.congr
    ((Homeomorph.smul g).subtype fun e ↦ ⟨ConnectedComponents.smul_mem_toSubMulAction hd, fun h ↦ by
      simpa using ConnectedComponents.smul_mem_toSubMulAction (H' := stabilizer G a)
        (eq_inv_smul_iff.2 hd.symm) h⟩) fun x y ↦ by
    -- Two points lie in one orbit exactly when they have the same image in `E ×_G A`.
    rw [← Quotient.eq, ← Quotient.eq, ← (componentMap_injective c a).eq_iff,
      ← (componentMap_injective d b).eq_iff]
    simp [hb]

/-- The change of representatives sends the orbit of `e` to that of `g e`. -/
@[simp]
theorem componentHomeomorph_mk (hd : d = g • c) (hb : b = g • a)
    (x : c.toSubMulAction (stabilizer G a)) :
    componentHomeomorph g hd hb (Quotient.mk _ x) =
      Quotient.mk _ ⟨g • (x : E), ConnectedComponents.smul_mem_toSubMulAction hd x.property⟩ :=
  Homeomorph.Quotient.congr_mk _ _ x

/-- The inverse change of representatives sends the orbit of `e` to that of `g⁻¹ e`. -/
@[simp]
theorem componentHomeomorph_symm_mk (hd : d = g • c) (hb : b = g • a)
    (y : d.toSubMulAction (stabilizer G b)) :
    (componentHomeomorph g hd hb).symm (Quotient.mk _ y) =
      Quotient.mk _ ⟨g⁻¹ • (y : E),
        ConnectedComponents.smul_mem_toSubMulAction (eq_inv_smul_iff.2 hd.symm) y.property⟩ := by
  simp only [Homeomorph.symm_apply_eq, componentHomeomorph_mk, smul_inv_smul]

/-- The change of representatives is compatible with the maps to `E ×_G A`. -/
@[simp]
theorem componentMap_componentHomeomorph (hd : d = g • c) (hb : b = g • a)
    (y : orbitRel.Quotient (stabilizer (stabilizer G a) c) (c.toSubMulAction (stabilizer G a))) :
    componentMap d b (componentHomeomorph g hd hb y) = componentMap c a y := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  rw [componentHomeomorph_mk, componentMap_mk, componentMap_mk, hb, mk_smul_left, inv_smul_smul]

end ChangeOfRepresentatives

/-! ### Finiteness -/

omit [ContinuousConstSMul G E] in
/-- If `E` has finitely many connected components and `G` has finitely many orbits on `A`, the
balanced product `E ×_G A` has finitely many connected components: it is the union of the images of
finitely many maps `e ↦ [e, a]`. -/
instance finite_connectedComponents [TopologicalSpace A] [Finite (ConnectedComponents E)]
    [Finite (orbitRel.Quotient G A)] : Finite (ConnectedComponents (BalancedProduct G E A)) := by
  have hcont (a : A) : Continuous fun e : E ↦ mk G e a := continuous_mk.comp (.prodMk_left a)
  refine .of_surjective (fun p : ConnectedComponents E × orbitRel.Quotient G A ↦
    (hcont p.2.out).connectedComponentsMap p.1) fun z ↦ ?_
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe z
  induction z using ind with | h e b
  obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G A) b))
  refine ⟨((g • e : E), Quotient.mk _ b), ((hcont _).connectedComponentsMap_mk _).trans ?_⟩
  rw [mk_smul_left, ← hg, inv_smul_smul]

variable [TopologicalSpace A]

/-- The map `Γ\c → E ×_G A` is continuous. -/
@[fun_prop]
theorem continuous_componentMap (c : ConnectedComponents E) (a : A) :
    Continuous (componentMap (G := G) c a) :=
  isQuotientMap_quotient_mk'.continuous_iff.2 <|
    ((continuous_mk.comp (.prodMk_left a)).comp continuous_subtypeVal).congr fun e ↦
      (componentMap_mk c a e).symm

/-- If the connected component `c` of `E` is open and the labels are discrete, the quotient `Γ\c` is
an open subspace of `E ×_G A`. -/
theorem isOpenEmbedding_componentMap [DiscreteTopology A] {c : ConnectedComponents E}
    (hc : IsOpen (ConnectedComponents.mk ⁻¹' {c} : Set E)) (a : A) :
    IsOpenEmbedding (componentMap (G := G) c a) :=
  (isOpenEmbedding_orbitRelQuotientStabilizerMap a).comp
    (ConnectedComponents.isOpenEmbedding_orbitRelQuotientMap_toSubMulAction hc)

/-! ### The connected components -/

/-- The projection `E ×_G A → π₀(E) ×_G A` is continuous. -/
@[fun_prop]
theorem continuous_componentClass :
    Continuous (componentClass : BalancedProduct G E A → _) :=
  MulActionHom.continuous_orbitRelQuotientMap _ <|
    ConnectedComponents.continuous_coe.prodMap continuous_id

section TotallyDisconnected

variable [TotallyDisconnectedSpace (BalancedProduct G (ConnectedComponents E) A)]

/-- If `π₀(E) ×_G A` is totally disconnected, for instance if the connected components of `E` are
open and the labels are discrete, two points of `E ×_G A` have the same class in `π₀(E) ×_G A`
exactly when they lie in the same connected component. -/
theorem componentClass_eq_componentClass_iff {z w : BalancedProduct G E A} :
    componentClass z = componentClass w ↔
      (z : ConnectedComponents (BalancedProduct G E A)) = w := by
  refine ⟨fun h ↦ ?_, fun h ↦
    continuous_componentClass.image_eq_of_connectedComponent_eq z w
      (ConnectedComponents.coe_eq_coe.1 h)⟩
  induction z using ind with | h e a
  induction w using ind with | h e' a'
  rw [componentClass_mk, componentClass_mk] at h
  obtain ⟨g, hg, rfl⟩ := mk_eq_mk_iff.1 h
  -- The points `e` and `g e'` lie in one component of `E`, and the map `[·, g a']` is continuous.
  have hcont : Continuous fun e : E ↦ mk G e (g • a') := continuous_mk.comp (.prodMk_left _)
  rw [← hcont.connectedComponentsMap_mk, ← hg, ConnectedComponents.smul_mk,
    hcont.connectedComponentsMap_mk, mk_smul_left, inv_smul_smul]

/-- **The connected components of a balanced product.** If `π₀(E) ×_G A` is totally
disconnected, for instance if the connected components of `E` are open and the labels are discrete,
the connected component of `[e, a]` is the image of the quotient `Γ\c` of the connected component
`c` of `e`. -/
theorem range_componentMap_coe (e : E) (a : A) :
    range (componentMap (G := G) (e : ConnectedComponents E) a) =
      connectedComponent (mk G e a) := by
  ext z
  rw [range_componentMap, mem_preimage, mem_singleton_iff, ← componentClass_mk,
    componentClass_eq_componentClass_iff, ConnectedComponents.coe_eq_coe']

/-- **The set of connected components of a balanced product.** If `π₀(E) ×_G A` is totally
disconnected, for instance if the connected components of `E` are open and the labels are discrete,
it is the set of connected components of `E ×_G A`. -/
def connectedComponentsEquiv :
    ConnectedComponents (BalancedProduct G E A) ≃ BalancedProduct G (ConnectedComponents E) A :=
  Setoid.surjectiveKerEqEquiv (connectedComponentSetoid _)
    ⟨componentClass, componentClass_surjective, Setoid.ext fun z w ↦ by
      rw [Setoid.ker_def, componentClass_eq_componentClass_iff, ConnectedComponents.coe_eq_coe]
      -- By definition `connectedComponentSetoid` relates points with the same component.
      exact Iff.rfl⟩

/-- The component of `z` corresponds to the class of `z`. -/
@[simp]
theorem connectedComponentsEquiv_coe (z : BalancedProduct G E A) :
    connectedComponentsEquiv (z : ConnectedComponents (BalancedProduct G E A)) =
      componentClass z :=
  -- The component of `z` is by definition its class for `connectedComponentSetoid`.
  Setoid.surjectiveKerEqEquiv_apply_mk _ _ z

/-- The class `[c, a]` of the component `c` of `e` corresponds to the component of `[e, a]`. -/
@[simp]
theorem connectedComponentsEquiv_symm_mk (e : E) (a : A) :
    connectedComponentsEquiv.symm (mk G (e : ConnectedComponents E) a) = mk G e a := by
  rw [Equiv.symm_apply_eq, connectedComponentsEquiv_coe, componentClass_mk]

end TotallyDisconnected

/-! ### Connected `E` -/

section Connected

omit [ContinuousConstSMul G E]

variable [TotallyDisconnectedSpace (orbitRel.Quotient G A)]

/-- **The connected components of `E ×_G A` for preconnected `E`.** If the orbit space of `A` is
totally disconnected, for instance if the labels are discrete, the connected component of `[e, a]`
is the image of `G_a\E`, where `G_a` is the stabilizer of `a`. No continuity of the actions is
needed. -/
theorem range_orbitRelQuotientStabilizerMap_eq_connectedComponent [PreconnectedSpace E] (e : E)
    (a : A) :
    range (TauCeti.MulAction.orbitRelQuotientStabilizerMap (G := G) (X := E) a) =
      connectedComponent (mk G e a) := by
  refine Subset.antisymm ?_ fun z hz ↦ ?_
  · rw [range_orbitRelQuotientStabilizerMap_eq_range_mk]
    exact (isPreconnected_range (continuous_mk.comp (.prodMk_left a))).subset_connectedComponent
      ⟨e, rfl⟩
  · rw [range_orbitRelQuotientStabilizerMap, mem_preimage, mem_singleton_iff, ← orbitProj_mk e a]
    exact continuous_orbitProj.image_eq_of_connectedComponent_eq z _
      (connectedComponent_eq hz).symm

/-- For preconnected `E` and a totally disconnected orbit space of `A`, the connected component of
`[e, a]` consists of the classes `[e', a]` for `e'` in `E`. -/
theorem connectedComponent_mk [PreconnectedSpace E] (e : E) (a : A) :
    connectedComponent (mk G e a) = range fun e' : E ↦ mk G e' a := by
  rw [← range_orbitRelQuotientStabilizerMap_eq_connectedComponent,
    range_orbitRelQuotientStabilizerMap_eq_range_mk]

/-- For preconnected `E` and a totally disconnected orbit space of `A`, two points of `E ×_G A` lie
in the same connected component exactly when their labels lie in the same orbit. -/
theorem connectedComponents_coe_eq_coe_iff_orbitProj_eq [PreconnectedSpace E]
    {z w : BalancedProduct G E A} :
    (z : ConnectedComponents (BalancedProduct G E A)) = w ↔ orbitProj z = orbitProj w := by
  induction w using ind with | h e a
  rw [ConnectedComponents.coe_eq_coe', ← range_orbitRelQuotientStabilizerMap_eq_connectedComponent,
    range_orbitRelQuotientStabilizerMap, mem_preimage, mem_singleton_iff, orbitProj_mk]

/-- **The set of connected components of `E ×_G A` for connected `E`.** If the orbit space of `A` is
totally disconnected, for instance if the labels are discrete, it is the set of orbits of `G`
on `A`. -/
def connectedComponentsEquivOrbitRelQuotient [ConnectedSpace E] :
    ConnectedComponents (BalancedProduct G E A) ≃ orbitRel.Quotient G A :=
  Setoid.surjectiveKerEqEquiv (connectedComponentSetoid _)
    ⟨orbitProj, orbitProj_surjective, Setoid.ext fun z w ↦ by
      rw [Setoid.ker_def, ← connectedComponents_coe_eq_coe_iff_orbitProj_eq,
        ConnectedComponents.coe_eq_coe]
      -- By definition `connectedComponentSetoid` relates points with the same component.
      exact Iff.rfl⟩

/-- The component of `z` corresponds to the orbit of its label. -/
@[simp]
theorem connectedComponentsEquivOrbitRelQuotient_coe [ConnectedSpace E]
    (z : BalancedProduct G E A) :
    connectedComponentsEquivOrbitRelQuotient (z : ConnectedComponents (BalancedProduct G E A)) =
      orbitProj z :=
  -- The component of `z` is by definition its class for `connectedComponentSetoid`.
  Setoid.surjectiveKerEqEquiv_apply_mk _ _ z

/-- The orbit of `a` corresponds to the component of `[e, a]`, for every point `e` of `E`. -/
theorem connectedComponentsEquivOrbitRelQuotient_symm_mk [ConnectedSpace E] (e : E) (a : A) :
    connectedComponentsEquivOrbitRelQuotient.symm (Quotient.mk (orbitRel G A) a) =
      (mk G e a : ConnectedComponents (BalancedProduct G E A)) := by
  rw [Equiv.symm_apply_eq, connectedComponentsEquivOrbitRelQuotient_coe, orbitProj_mk]

end Connected

/-! ### The decomposition -/

variable [DiscreteTopology (ConnectedComponents E)] [DiscreteTopology A] {ι : Type*}

/-- **The decomposition of a balanced product into connected components.** Suppose that the
connected components of `E` are open and the labels are discrete, and let `(c i, a i)` represent the
classes in `π₀(E) ×_G A`. The maps `[e] ↦ [e, a i]` form a homeomorphism from the disjoint union of
the quotients `Γ_i\(c i)`, where `Γ_i` is the stabilizer of `c i` in the stabilizer of `a i`, onto
`E ×_G A`. -/
def sigmaComponentHomeomorph (c : ι → ConnectedComponents E) (a : ι → A)
    (h : Function.Bijective fun i ↦ mk G (c i) (a i)) :
    (Σ i, orbitRel.Quotient (stabilizer (stabilizer G (a i)) (c i))
      ((c i).toSubMulAction (stabilizer G (a i)))) ≃ₜ BalancedProduct G E A :=
  (isOpenEmbedding_sigma (fun i ↦ isOpenEmbedding_componentMap
    ((isOpen_discrete {c i}).preimage ConnectedComponents.continuous_coe) (a i)) fun i j hij ↦ by
    rw [Function.onFun, range_componentMap, range_componentMap]
    exact (disjoint_singleton.2 (h.1.ne hij)).preimage _).isEmbedding.toHomeomorphOfSurjective
      fun z ↦ by
        obtain ⟨i, hi⟩ := h.2 (componentClass z)
        obtain ⟨x, hx⟩ := (range_componentMap (c i) (a i)).ge hi.symm
        exact ⟨⟨i, x⟩, hx⟩

/-- On the piece of `i` the decomposition is the map `Γ_i\(c i) → E ×_G A`. -/
theorem sigmaComponentHomeomorph_apply (c : ι → ConnectedComponents E) (a : ι → A)
    (h : Function.Bijective fun i ↦ mk G (c i) (a i)) (i : ι)
    (x : orbitRel.Quotient (stabilizer (stabilizer G (a i)) (c i))
      ((c i).toSubMulAction (stabilizer G (a i)))) :
    sigmaComponentHomeomorph c a h ⟨i, x⟩ = componentMap (c i) (a i) x :=
  IsEmbedding.toHomeomorphOfSurjective_apply _ _ _

/-- The decomposition sends the orbit of `e` in the piece of `i` to `[e, a i]`. -/
@[simp]
theorem sigmaComponentHomeomorph_mk (c : ι → ConnectedComponents E) (a : ι → A)
    (h : Function.Bijective fun i ↦ mk G (c i) (a i)) (i : ι)
    (e : (c i).toSubMulAction (stabilizer G (a i))) :
    sigmaComponentHomeomorph c a h ⟨i, Quotient.mk _ e⟩ = mk G (e : E) (a i) :=
  (sigmaComponentHomeomorph_apply c a h i _).trans (componentMap_mk (c i) (a i) e)

end

end TauCeti.BalancedProduct
