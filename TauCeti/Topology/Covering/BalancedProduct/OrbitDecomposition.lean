/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Covering.BalancedProduct.Basic
public import TauCeti.Algebra.GroupAction.DiagonalOrbits

/-!
# Orbitwise decomposition of balanced products

When every label orbit in `A` is open, the balanced product `E ×_G A` is the topological
disjoint union of `E ×_G o.orbit`, indexed by the label orbits `o`. This holds in particular
for discrete labels. The comparison includes each orbit's labels into `A` and keeps the point
of `E` fixed. It commutes with every invariant projection
from `E`, so it decomposes associated covering spaces over their base, not just their total
spaces. This decomposition needs neither freeness, transitivity, nor continuity of the actions.

The algebraic construction uses Mathlib's `MulAction.selfEquivSigmaOrbits'` and Tau Ceti's
`MulAction.orbitRelQuotientSigmaEquiv` and `MulAction.orbitRelQuotientCongr`.

If the labels are discrete and `G` acts on `E` by homeomorphisms, each orbit can be
replaced by one label `a` and its stabilizer `G_a`: the map `G_a\E → E ×_G A`, `[e] ↦ [e, a]`, is
an open embedding onto the classes with label in the orbit of `a`
(`TauCeti.BalancedProduct.isOpenEmbedding_orbitRelQuotientStabilizerMap`), for nonempty `E` a
homeomorphism exactly when `G` acts transitively on `A`
(`TauCeti.BalancedProduct.isHomeomorph_orbitRelQuotientStabilizerMap_iff`), and a family
`a_i` with one label in each orbit gives a homeomorphism `⊔_i G_{a_i}\E ≃ E ×_G A`
(`TauCeti.BalancedProduct.stabilizerHomeomorph`).
-/

public section

namespace TauCeti.BalancedProduct

open Topology

variable {G E A : Type*} [Group G] [MulAction G A]

/-- Forget the orbit index of a label, retaining the point of `E`. -/
private def orbitPairsEquiv :
    (Σ o : MulAction.orbitRel.Quotient G A, E × o.orbit) ≃ E × A :=
  ((Equiv.sigmaCongrRight fun o : MulAction.orbitRel.Quotient G A =>
      Equiv.prodComm E o.orbit).trans
    (Equiv.sigmaProdDistrib (fun o : MulAction.orbitRel.Quotient G A => o.orbit) E).symm).trans
    ((Equiv.prodCongr (MulAction.selfEquivSigmaOrbits' G A).symm (Equiv.refl E)).trans
      (Equiv.prodComm A E))

@[simp]
private theorem orbitPairsEquiv_apply (o : MulAction.orbitRel.Quotient G A)
    (e : E) (a : o.orbit) : orbitPairsEquiv (G := G) ⟨o, e, a⟩ = (e, (a : A)) :=
  (rfl)

private theorem orbitPairsEquiv_smul [SMul G E] (g : G)
    (p : Σ o : MulAction.orbitRel.Quotient G A, E × o.orbit) :
    orbitPairsEquiv (g • p) = (MulEquiv.refl G) g • orbitPairsEquiv p := by
  obtain ⟨o, e, a⟩ := p
  rfl

variable [MulAction G E]

/-- A balanced product is the disjoint union of the balanced products of its label orbits.
The map on each summand is induced by inclusion of the orbit into `A`. -/
def orbitEquiv : (Σ o : MulAction.orbitRel.Quotient G A, BalancedProduct G E o.orbit) ≃
    BalancedProduct G E A :=
  MulAction.orbitRelQuotientSigmaEquiv.symm.trans
    (MulAction.orbitRelQuotientCongr (MulEquiv.refl G)
      (orbitPairsEquiv (G := G) (E := E) (A := A))
      (orbitPairsEquiv_smul (G := G) (E := E) (A := A)))

/-- On representatives, the orbit decomposition simply forgets orbit membership. -/
@[simp]
theorem orbitEquiv_mk (o : MulAction.orbitRel.Quotient G A) (e : E) (a : o.orbit) :
    orbitEquiv ⟨o, mk G e a⟩ = mk G e (a : A) := by
  simp only [orbitEquiv, mk, ← Quotient.mk''_eq_mk, Equiv.trans_apply,
    MulAction.orbitRelQuotientSigmaEquiv_symm_mk]
  exact (MulAction.orbitRelQuotientCongr_mk (MulEquiv.refl G)
    (orbitPairsEquiv (G := G) (E := E) (A := A))
    (orbitPairsEquiv_smul (G := G) (E := E) (A := A)) ⟨o, e, a⟩).trans
      (congrArg Quotient.mk'' (orbitPairsEquiv_apply o e a))

/-- The inverse comparison places a representative in the summand of its label orbit. -/
@[simp]
theorem orbitEquiv_symm_mk (e : E) (a : A) :
    (orbitEquiv (G := G)).symm (mk G e a) =
      ⟨Quotient.mk'' a, mk G e ⟨a, MulAction.mem_orbit_self a⟩⟩ := by
  apply (orbitEquiv (G := G)).injective
  rw [Equiv.apply_symm_apply, orbitEquiv_mk]

/-- On an arbitrary summand, the orbit comparison is the map induced by label inclusion. -/
theorem orbitEquiv_apply (o : MulAction.orbitRel.Quotient G A)
    (z : BalancedProduct G E o.orbit) :
    orbitEquiv ⟨o, z⟩ =
      mapRight Subtype.val (fun _ _ => MulAction.orbitRel.Quotient.orbit.coe_smul) z := by
  induction z using Quotient.inductionOn with
  | h p =>
    rw [mapRight_mk]
    exact orbitEquiv_mk o p.1 p.2

section Topology

variable [TopologicalSpace E] [TopologicalSpace A]
  (hopen : ∀ o : MulAction.orbitRel.Quotient G A, IsOpen o.orbit)

/-- The orbitwise comparison is a homeomorphism when every label orbit is open.
No continuity of either action is needed. -/
def orbitHomeomorph : (Σ o : MulAction.orbitRel.Quotient G A, BalancedProduct G E o.orbit) ≃ₜ
    BalancedProduct G E A where
  toEquiv := orbitEquiv
  continuous_toFun := by
    apply continuous_sigma
    intro o
    exact (continuous_mapRight _ _ continuous_subtypeVal).congr
      (fun z => (orbitEquiv_apply o z).symm)
  continuous_invFun := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    -- Open orbit inclusions make the decomposition of representatives a homeomorphism.
    have hp : Continuous (orbitPairsEquiv (G := G) (E := E) (A := A)).symm :=
      (orbitPairsEquiv.toHomeomorphOfContinuousOpen
        (continuous_sigma fun _ => continuous_fst.prodMk continuous_snd.subtypeVal)
        (isOpenMap_sigma.mpr fun o =>
          IsOpenMap.id.prodMap (hopen o).isOpenMap_subtypeVal)).symm.continuous
    have hm : Continuous (fun p : Σ o : MulAction.orbitRel.Quotient G A, E × o.orbit =>
        (⟨p.1, @Quotient.mk' (E × p.1.orbit) (MulAction.orbitRel G _) p.2⟩ :
          Σ o : MulAction.orbitRel.Quotient G A, BalancedProduct G E o.orbit)) :=
      continuous_sigma fun o => continuous_sigmaMk.comp
        (continuous_quotient_mk' : Continuous
          (@Quotient.mk' (E × o.orbit) (MulAction.orbitRel G _)))
    -- The inverse on quotient classes is induced by the inverse on representatives.
    convert hm.comp hp using 1
    funext p
    obtain ⟨⟨o, e, a⟩, rfl⟩ := (orbitPairsEquiv (G := G) (E := E) (A := A)).surjective p
    simp only [Function.comp_apply, Equiv.invFun_as_coe]
    rw [Equiv.symm_apply_apply]
    apply orbitEquiv.injective
    simpa only [Equiv.apply_symm_apply, orbitPairsEquiv_apply, mk, Quotient.mk'] using
      (orbitEquiv_mk o e a).symm

/-- The topological orbit decomposition has underlying equivalence `orbitEquiv`. -/
@[simp]
theorem orbitHomeomorph_toEquiv :
    (orbitHomeomorph (E := E) hopen).toEquiv = orbitEquiv :=
  (rfl)

/-- Each orbit summand is included by the equivariant inclusion of labels. -/
theorem orbitHomeomorph_apply (o : MulAction.orbitRel.Quotient G A)
    (z : BalancedProduct G E o.orbit) :
    orbitHomeomorph hopen ⟨o, z⟩ =
      mapRight Subtype.val (fun _ _ => MulAction.orbitRel.Quotient.orbit.coe_smul) z :=
  orbitEquiv_apply o z

/-- The topological comparison keeps the point of `E` and forgets orbit membership. -/
@[simp]
theorem orbitHomeomorph_mk (o : MulAction.orbitRel.Quotient G A) (e : E) (a : o.orbit) :
    orbitHomeomorph hopen ⟨o, mk G e a⟩ = mk G e (a : A) :=
  orbitEquiv_mk o e a

/-- The inverse comparison places a representative in the summand of its label orbit. -/
@[simp]
theorem orbitHomeomorph_symm_mk (e : E) (a : A) :
    (orbitHomeomorph hopen).symm (mk G e a) =
      ⟨Quotient.mk'' a, mk G e ⟨a, MulAction.mem_orbit_self a⟩⟩ :=
  orbitEquiv_symm_mk e a

end Topology

variable {X : Type*} {q : E → X} (hq : ∀ (g : G) (e : E), q (g • e) = q e)

/-- The orbit decomposition commutes with the invariant projection from `E`. -/
@[simp]
theorem proj_orbitEquiv (o : MulAction.orbitRel.Quotient G A)
    (z : BalancedProduct G E o.orbit) :
    proj A hq (orbitEquiv ⟨o, z⟩) = proj o.orbit hq z := by
  rw [orbitEquiv_apply]
  exact proj_mapRight hq _ _ z

/-- The topological decomposition is over the base of the invariant projection. -/
@[simp]
theorem proj_orbitHomeomorph [TopologicalSpace E] [TopologicalSpace A]
    (hopen : ∀ o : MulAction.orbitRel.Quotient G A, IsOpen o.orbit)
    (o : MulAction.orbitRel.Quotient G A)
    (z : BalancedProduct G E o.orbit) :
    proj A hq (orbitHomeomorph hopen ⟨o, z⟩) = proj o.orbit hq z := by
  rw [orbitHomeomorph_apply]
  exact proj_mapRight hq _ _ z

/-! ### One label in each orbit -/

/-- The classes `[e, a]` with fixed label `a` are the classes lying over the orbit of `a`. -/
theorem range_orbitRelQuotientStabilizerMap (a : A) :
    Set.range (TauCeti.MulAction.orbitRelQuotientStabilizerMap (G := G) (X := E) a) =
      orbitProj ⁻¹' {Quotient.mk (MulAction.orbitRel G A) a} := by
  ext z
  induction z using ind with
  | h e b =>
    rw [Set.mem_preimage, orbitProj_mk, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, h⟩
      induction x using Quotient.inductionOn with
      | h e' =>
        rw [TauCeti.MulAction.orbitRelQuotientStabilizerMap_mk] at h
        simpa using congrArg orbitProj h.symm
    · intro h
      obtain ⟨g, rfl⟩ := Quotient.exact h
      exact ⟨Quotient.mk'' (g⁻¹ • e),
        (TauCeti.MulAction.orbitRelQuotientStabilizerMap_mk _ _).trans (mk_smul_right g e a).symm⟩

/-- The image of `G_a\E`, where `G_a` is the stabilizer of `a`, consists of the classes `[e, a]`
for `e` in `E`. -/
theorem range_orbitRelQuotientStabilizerMap_eq_range_mk (a : A) :
    Set.range (TauCeti.MulAction.orbitRelQuotientStabilizerMap (G := G) (X := E) a) =
      Set.range fun e : E ↦ mk G e a := by
  rw [← Quotient.mk_surjective.range_comp]
  exact congrArg Set.range (funext (TauCeti.MulAction.orbitRelQuotientStabilizerMap_mk a))

section Stabilizer

variable [TopologicalSpace E] [TopologicalSpace A] [DiscreteTopology A] [ContinuousConstSMul G E]

/-- **Classes with a fixed label.** For discrete labels, `[e] ↦ [e, a]` is an open embedding of the
orbit space of the stabilizer of `a` into the balanced product. -/
theorem isOpenEmbedding_orbitRelQuotientStabilizerMap (a : A) :
    IsOpenEmbedding (TauCeti.MulAction.orbitRelQuotientStabilizerMap (G := G) (X := E) a) := by
  have : ContinuousConstSMul G A := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  -- On representatives the map is `e ↦ [e, a]`, the open map `e ↦ (e, a)` followed by a projection.
  have hcomp : TauCeti.MulAction.orbitRelQuotientStabilizerMap (G := G) (X := E) a ∘
      Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G a) E) = fun e ↦ mk G e a :=
    funext (TauCeti.MulAction.orbitRelQuotientStabilizerMap_mk a)
  have hopen : IsOpenMap fun e : E ↦ (e, a) := fun U hU ↦ by
    simpa [Set.prod_singleton] using hU.prod (isOpen_discrete {a})
  refine .of_continuous_injective_isOpenMap (isQuotientMap_quotient_mk'.continuous_iff.2 ?_)
    (TauCeti.MulAction.orbitRelQuotientStabilizerMap_injective a)
    (IsOpenMap.of_comp continuous_quot_mk Quot.mk_surjective ?_)
  · exact hcomp ▸ continuous_mk.comp (.prodMk_left a)
  · exact hcomp ▸ isOpenMap_quotient_mk'_mul.comp hopen

/-- Let the labels be discrete and let `G` act on the nonempty space `E` by homeomorphisms.
Attaching one label `a` is a homeomorphism from the orbit space of the stabilizer of `a` onto the
balanced product exactly when `G` acts transitively on the labels. -/
theorem isHomeomorph_orbitRelQuotientStabilizerMap_iff [Nonempty E] (a : A) :
    IsHomeomorph (TauCeti.MulAction.orbitRelQuotientStabilizerMap (G := G) (X := E) a) ↔
      MulAction.IsPretransitive G A := by
  rw [isHomeomorph_iff_isEmbedding_surjective,
    TauCeti.MulAction.orbitRelQuotientStabilizerMap_surjective_iff, and_iff_right]
  exact (isOpenEmbedding_orbitRelQuotientStabilizerMap a).isEmbedding

/-- **The decomposition of a balanced product by stabilizers.** For discrete labels and a family of
labels `a i`, one in each orbit, the map `[e] ↦ [e, a i]` is a homeomorphism from the disjoint union
of the orbit spaces of the stabilizers of the `a i` onto the balanced product. -/
noncomputable def stabilizerHomeomorph {ι : Type*} (a : ι → A)
    (ha : Function.Bijective fun i ↦ Quotient.mk (MulAction.orbitRel G A) (a i)) :
    (Σ i, MulAction.orbitRel.Quotient (MulAction.stabilizer G (a i)) E) ≃ₜ BalancedProduct G E A :=
  Equiv.toHomeomorphOfContinuousOpen
    (.ofBijective (fun x ↦ TauCeti.MulAction.orbitRelQuotientStabilizerMap (a x.1) x.2) <| by
      have hproj (i) (x : MulAction.orbitRel.Quotient (MulAction.stabilizer G (a i)) E) :
          orbitProj (TauCeti.MulAction.orbitRelQuotientStabilizerMap (a i) x) =
            Quotient.mk (MulAction.orbitRel G A) (a i) :=
        (range_orbitRelQuotientStabilizerMap (a i)).le ⟨x, rfl⟩
      constructor
      · rintro ⟨i, x⟩ ⟨j, y⟩ h
        obtain rfl : i = j :=
          ha.1 ((hproj i x).symm.trans ((congrArg orbitProj h).trans (hproj j y)))
        exact congrArg _ (TauCeti.MulAction.orbitRelQuotientStabilizerMap_injective _ h)
      · intro z
        obtain ⟨i, hi⟩ := ha.2 (orbitProj z)
        obtain ⟨x, hx⟩ := (range_orbitRelQuotientStabilizerMap (a i)).ge hi.symm
        exact ⟨⟨i, x⟩, hx⟩)
    (continuous_sigma fun i ↦ (isOpenEmbedding_orbitRelQuotientStabilizerMap (a i)).continuous)
    (isOpenMap_sigma.2 fun i ↦ (isOpenEmbedding_orbitRelQuotientStabilizerMap (a i)).isOpenMap)

/-- On the summand of `i` the decomposition attaches the label `a i`. -/
theorem stabilizerHomeomorph_apply {ι : Type*} (a : ι → A)
    (ha : Function.Bijective fun i ↦ Quotient.mk (MulAction.orbitRel G A) (a i)) (i : ι)
    (x : MulAction.orbitRel.Quotient (MulAction.stabilizer G (a i)) E) :
    stabilizerHomeomorph a ha ⟨i, x⟩ =
      TauCeti.MulAction.orbitRelQuotientStabilizerMap (a i) x :=
  (rfl)

/-- On representatives, the decomposition sends the class of `e` in the summand of `i` to
`[e, a i]`. -/
@[simp]
theorem stabilizerHomeomorph_mk {ι : Type*} (a : ι → A)
    (ha : Function.Bijective fun i ↦ Quotient.mk (MulAction.orbitRel G A) (a i)) (i : ι) (e : E) :
    stabilizerHomeomorph a ha ⟨i, Quotient.mk _ e⟩ = mk G e (a i) :=
  TauCeti.MulAction.orbitRelQuotientStabilizerMap_mk (a i) e

/-- The inverse of the decomposition sends `[e, a i]` to the class of `e` in the summand of `i`. -/
@[simp]
theorem stabilizerHomeomorph_symm_mk {ι : Type*} (a : ι → A)
    (ha : Function.Bijective fun i ↦ Quotient.mk (MulAction.orbitRel G A) (a i)) (i : ι) (e : E) :
    (stabilizerHomeomorph a ha).symm (mk G e (a i)) = ⟨i, Quotient.mk _ e⟩ := by
  rw [Homeomorph.symm_apply_eq, stabilizerHomeomorph_mk]

end Stabilizer

end TauCeti.BalancedProduct
