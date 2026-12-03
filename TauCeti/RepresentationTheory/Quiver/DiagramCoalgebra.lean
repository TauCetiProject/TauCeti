/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.DualCoalgebra
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.SubquotientHull
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Corestrict
public import TauCeti.Algebra.Coalgebra.DirectLimit
public import TauCeti.RepresentationTheory.Quiver.CompatibleEnd

/-!
# The diagram coalgebra of a representation of a quiver

Let `T` be a representation of a quiver `D` in finite-dimensional vector spaces over a field
`K`, that is, a prefunctor `D ⥤q ModuleCat K` with finite-dimensional values. For a finite set
`s` of vertices, the algebra `End(T|s)` of families of endomorphisms of the `T v`, `v ∈ s`,
commuting with `T f` for every edge `f` between vertices of `s`
(`Prefunctor.compatibleEnd T s Set.univ`) is finite-dimensional, so its linear dual
`End(T|s)^∨` is a coalgebra. Restriction `End(T|t) → End(T|s)` for `s ⊆ t` dualizes to a
coalgebra map `End(T|s)^∨ → End(T|t)^∨`, and Nori's *diagram coalgebra* is the directed colimit
`A(D,T) = colim_s End(T|s)^∨`.

The restriction maps need not be surjective, so the transition maps need not be injective, and
the stages `End(T|s)^∨` need not embed into `A(D,T)`: `A(D,T)` is the union of their images, not of
the stages themselves.

Each vertex module `T v` is a module over `End(T|s)` for `v ∈ s`, hence a right comodule over
`End(T|s)^∨`; these comodules are compatible with the transition maps, so `T v` is a finite right
`A(D,T)`-comodule, independently of `s`. Every `T f` is a morphism of these comodules. This lifts
`T` to a representation `D ⥤q FGComoduleCat K A(D,T)` whose composite with the forgetful
functor is `T`, and which sends edges represented by isomorphisms to isomorphisms. Nori's diagram
category is the category of finite right comodules over `A(D,T)`, and this representation is the
canonical lift of `T` to it.

The lifted vertices generate the diagram category. A functional on `A(D,T)` restricts on each
stage to evaluation at some `a ∈ End(T|s)`, and if it kills the matrix coefficients of every
`T v` then every component of `a` vanishes. So these coefficients span `A(D,T)`, and since
membership in a finite-sum and subquotient hull is cut out by coefficients, every finite
`A(D,T)`-comodule is a subquotient of a finite direct sum of lifted vertices.

The stages are indexed by finite sets of vertices with all edges between them; the edge set may
be infinite, since the vertices alone bound the dimension of `End(T|s)`. For a diagram with no
vertices the only stage is the dual of the zero algebra, so `A(D,T)` is zero.

## Main definitions

* `Prefunctor.DiagramStage T s`: the dual coalgebra `End(T|s)^∨` of the stage `s`.
* `Prefunctor.diagramTransition T h`: the transition map `End(T|s)^∨ →ₗc End(T|t)^∨` for
  `h : s ≤ t`.
* `Prefunctor.DiagramCoalgebra T`: the diagram coalgebra `A(D,T)`.
* `Prefunctor.toDiagramCoalgebra T s`: the canonical coalgebra map `End(T|s)^∨ →ₗc A(D,T)`.
* `Prefunctor.liftDiagramCoalgebra`: the universal property of the colimit.
* `Prefunctor.diagramComodule T v`: the right `A(D,T)`-comodule structure on `T v`.
* `Prefunctor.diagramLift T`: the lift `D ⥤q FGComoduleCat K A(D,T)` of `T`.
* `CategoryTheory.ReflPrefunctor.diagramLift T`: the lift of a representation of a diagram, which
  sends distinguished identity edges to identities.

## Main results

* `Prefunctor.diagramComodule_coact`: the coaction on `T v` is computed at any stage containing
  `v`.
* `Prefunctor.map_comp_diagramComodule_coact`: the map representing an edge is colinear.
* `Prefunctor.diagramLift_comp_forget`: forgetting the coactions recovers `T`.
* `Prefunctor.isIso_diagramLift_map`: edges represented by isomorphisms lift to isomorphisms.
* `Prefunctor.subsingleton_diagramCoalgebra`: the empty diagram has the zero coalgebra.
* `Prefunctor.iSup_matrixCoefficientSubmodule_diagramComodule_eq_top`: the matrix coefficients of
  the vertex comodules span `A(D,T)`.
* `Prefunctor.exists_subquotientHull_diagramLift`: every finite `A(D,T)`-comodule lies in the
  finite-sum and subquotient hull of `⨁_{v ∈ s} T v` for some finite set `s` of vertices.

## References

* A. Huber, S. Müller-Stach, *Periods and Nori motives*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete 65, Springer (2017), §§7.1–7.3.
* A. Huber, S. Müller-Stach, *On the relation between Nori motives and Kontsevich periods*,
  Appendix B (2014).
-/

public section

universe w v u u'

open CategoryTheory Limits TauCeti

namespace Prefunctor

variable {K : Type u'} [Field K] {D : Type u} [Quiver.{v} D] (T : D ⥤q ModuleCat.{w} K)

/-! ### The stages and transition maps -/

/-- The dual coalgebra `End(T|s)^∨` of the stage `s` of the diagram coalgebra: the convolution
dual of the algebra `End(T|s)` of compatible endomorphisms on the full subdiagram with vertex set
`s`. -/
@[expose] def DiagramStage (s : Finset D) : Type (max u w u') :=
  ConvolutionDual K (T.compatibleEnd (s : Set D) Set.univ)

noncomputable instance (s : Finset D) : AddCommGroup (T.DiagramStage s) :=
  inferInstanceAs (AddCommGroup (ConvolutionDual K (T.compatibleEnd (s : Set D) Set.univ)))

noncomputable instance (s : Finset D) : Module K (T.DiagramStage s) :=
  inferInstanceAs (Module K (ConvolutionDual K (T.compatibleEnd (s : Set D) Set.univ)))

variable [∀ v, Module.Finite K (T.obj v)]

/-- The stage `s` is the dual coalgebra of the finite-dimensional algebra `End(T|s)`. -/
noncomputable instance (s : Finset D) : Coalgebra K (T.DiagramStage s) :=
  inferInstanceAs (Coalgebra K (ConvolutionDual K (T.compatibleEnd (s : Set D) Set.univ)))

/-- The transition map of the diagram coalgebra from the stage `s` to a larger stage `t`: the
dual of the restriction map `End(T|t) → End(T|s)`. -/
noncomputable def diagramTransition {s t : Finset D} (h : s ≤ t) :
    T.DiagramStage s →ₗc[K] T.DiagramStage t :=
  ConvolutionDual.coalgMap K (T.compatibleEndRestrict (Finset.coe_subset.2 h) subset_rfl)

/-- A transition map evaluates a functional on `End(T|s)` by precomposing with restriction. -/
@[grind =]
theorem diagramTransition_apply_apply {s t : Finset D} (h : s ≤ t) (φ : T.DiagramStage s)
    (x : T.compatibleEnd (t : Set D) Set.univ) :
    (T.diagramTransition h φ).ofConv x =
      φ.ofConv (T.compatibleEndRestrict (Finset.coe_subset.2 h) subset_rfl x) :=
  ConvolutionDual.coalgMap_apply_apply K _ φ x

/-- The transition map from a stage to itself is the identity. -/
@[simp]
theorem diagramTransition_self (s : Finset D) (h : s ≤ s) :
    T.diagramTransition h = CoalgHom.id K _ := by
  simp only [diagramTransition, compatibleEndRestrict_id]
  exact ConvolutionDual.coalgMap_id K

/-- The transition maps compose. -/
@[simp]
theorem diagramTransition_comp {s t r : Finset D} (hst : s ≤ t) (htr : t ≤ r) :
    (T.diagramTransition htr).comp (T.diagramTransition hst) =
      T.diagramTransition (hst.trans htr) := by
  -- The stages are the dual coalgebras, so the composite is the dual of a composite.
  have h := ConvolutionDual.coalgMap_comp K
    (T.compatibleEndRestrict (E := Set.univ) (E' := Set.univ) (Finset.coe_subset.2 hst)
      subset_rfl)
    (T.compatibleEndRestrict (E := Set.univ) (E' := Set.univ) (Finset.coe_subset.2 htr)
      subset_rfl)
  rw [compatibleEndRestrict_comp] at h
  exact h.symm

/-- The stages and transition maps form a directed system. -/
instance : DirectedSystem T.DiagramStage
    fun _ _ h ↦ (T.diagramTransition h : T.DiagramStage _ →ₗ[K] _) where
  map_self s x := by
    rw [CoalgHom.coe_linearMapOfClass, diagramTransition_self, CoalgHom.id_apply]
  map_map {_ _ _} hst htr x := by
    rw [CoalgHom.coe_linearMapOfClass, CoalgHom.coe_linearMapOfClass,
      CoalgHom.coe_linearMapOfClass, ← T.diagramTransition_comp hst htr, CoalgHom.comp_apply]

/-! ### The diagram coalgebra -/

open scoped Classical in
/-- **Nori's diagram coalgebra** `A(D,T)`: the directed colimit, over the finite sets `s` of
vertices of `D`, of the dual coalgebras `End(T|s)^∨`, along `diagramTransition`. -/
@[expose] def DiagramCoalgebra : Type (max u w u') :=
  Module.DirectLimit T.DiagramStage fun _ _ h ↦ (T.diagramTransition h : T.DiagramStage _ →ₗ[K] _)

open scoped Classical in
noncomputable instance : AddCommGroup T.DiagramCoalgebra :=
  inferInstanceAs (AddCommGroup (Module.DirectLimit T.DiagramStage
    fun _ _ h ↦ (T.diagramTransition h : T.DiagramStage _ →ₗ[K] _)))

open scoped Classical in
noncomputable instance : Module K T.DiagramCoalgebra :=
  inferInstanceAs (Module K (Module.DirectLimit T.DiagramStage
    fun _ _ h ↦ (T.diagramTransition h : T.DiagramStage _ →ₗ[K] _)))

open scoped Classical in
/-- The coalgebra structure of the directed colimit of the stages
(`Module.DirectLimit.instCoalgebra`). -/
noncomputable instance : Coalgebra K T.DiagramCoalgebra :=
  Module.DirectLimit.instCoalgebra (C := T.DiagramStage) fun _ _ h ↦ T.diagramTransition h

open scoped Classical in
/-- The canonical coalgebra map from the dual coalgebra of the stage `s` to the diagram
coalgebra. -/
noncomputable def toDiagramCoalgebra (s : Finset D) :
    T.DiagramStage s →ₗc[K] T.DiagramCoalgebra :=
  Module.DirectLimit.ofCoalgHom (C := T.DiagramStage) (fun _ _ h ↦ T.diagramTransition h) s

/-- The canonical maps are compatible with the transition maps. -/
@[simp]
theorem toDiagramCoalgebra_comp_diagramTransition {s t : Finset D} (h : s ≤ t) :
    (T.toDiagramCoalgebra t).comp (T.diagramTransition h) = T.toDiagramCoalgebra s := by
  classical
  exact Module.DirectLimit.ofCoalgHom_comp (C := T.DiagramStage)
    (fun _ _ h ↦ T.diagramTransition h) h

/-- The canonical maps are compatible with the transition maps, elementwise. -/
@[simp]
theorem toDiagramCoalgebra_diagramTransition_apply {s t : Finset D} (h : s ≤ t)
    (φ : T.DiagramStage s) :
    T.toDiagramCoalgebra t (T.diagramTransition h φ) = T.toDiagramCoalgebra s φ :=
  CoalgHom.congr_fun (T.toDiagramCoalgebra_comp_diagramTransition h) φ

/-- Every element of the diagram coalgebra comes from some stage. -/
theorem exists_toDiagramCoalgebra_eq (a : T.DiagramCoalgebra) :
    ∃ (s : Finset D) (φ : T.DiagramStage s), T.toDiagramCoalgebra s φ = a := by
  classical
  obtain ⟨s, φ, rfl⟩ := Module.DirectLimit.exists_of a
  exact ⟨s, φ, Module.DirectLimit.ofCoalgHom_apply (C := T.DiagramStage) _ s φ⟩

/-- Two elements coming from the stages `s` and `t` are equal in the diagram coalgebra if and only
if they have the same image at some stage containing both `s` and `t`. -/
theorem toDiagramCoalgebra_eq_toDiagramCoalgebra_iff {s t : Finset D} (φ : T.DiagramStage s)
    (ψ : T.DiagramStage t) :
    T.toDiagramCoalgebra s φ = T.toDiagramCoalgebra t ψ ↔
      ∃ (r : Finset D) (hs : s ≤ r) (ht : t ≤ r),
        T.diagramTransition hs φ = T.diagramTransition ht ψ := by
  classical
  constructor
  · intro h
    have hsu : s ≤ s ∪ t := Finset.subset_union_left
    have htu : t ≤ s ∪ t := Finset.subset_union_right
    rw [← T.toDiagramCoalgebra_diagramTransition_apply hsu,
      ← T.toDiagramCoalgebra_diagramTransition_apply htu] at h
    -- `toDiagramCoalgebra` is `Module.DirectLimit.ofCoalgHom`, which agrees with
    -- `Module.DirectLimit.of`.
    have hof := Module.DirectLimit.ofCoalgHom_apply (C := T.DiagramStage)
      (fun _ _ h ↦ T.diagramTransition h) (s ∪ t)
    obtain ⟨r, hr, h⟩ :=
      Module.DirectLimit.exists_eq_of_of_eq (((hof _).symm.trans h).trans (hof _))
    refine ⟨r, hsu.trans hr, htu.trans hr, ?_⟩
    rw [← T.diagramTransition_comp hsu hr, ← T.diagramTransition_comp htu hr,
      CoalgHom.comp_apply, CoalgHom.comp_apply]
    exact h
  · rintro ⟨r, hs, ht, h⟩
    rw [← T.toDiagramCoalgebra_diagramTransition_apply hs, h,
      T.toDiagramCoalgebra_diagramTransition_apply]

/-- An element coming from the stage `s` vanishes in the diagram coalgebra if and only if it
vanishes at some larger stage. -/
theorem toDiagramCoalgebra_eq_zero_iff {s : Finset D} (φ : T.DiagramStage s) :
    T.toDiagramCoalgebra s φ = 0 ↔ ∃ (t : Finset D) (h : s ≤ t), T.diagramTransition h φ = 0 := by
  rw [← map_zero (T.toDiagramCoalgebra s), toDiagramCoalgebra_eq_toDiagramCoalgebra_iff]
  simp only [map_zero]
  exact ⟨fun ⟨t, h, _, ht⟩ ↦ ⟨t, h, ht⟩, fun ⟨t, h, ht⟩ ↦ ⟨t, h, h, ht⟩⟩

/-- **The empty diagram.** A quiver without vertices has the zero diagram coalgebra: its only stage
is the dual of the zero algebra of families indexed by the empty set. -/
theorem subsingleton_diagramCoalgebra [IsEmpty D] : Subsingleton T.DiagramCoalgebra := by
  have (s : Finset D) : Subsingleton (T.DiagramStage s) :=
    ⟨fun _ _ ↦ WithConv.ofConv_injective
      (LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero])⟩
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨s, φ, rfl⟩ := T.exists_toDiagramCoalgebra_eq a
  obtain ⟨t, ψ, rfl⟩ := T.exists_toDiagramCoalgebra_eq b
  rw [Subsingleton.elim φ 0, Subsingleton.elim ψ 0, map_zero, map_zero]

section Lift

variable {C : Type*} [AddCommMonoid C] [Module K C] [Coalgebra K C]
  (g : ∀ s, T.DiagramStage s →ₗc[K] C)
  (hg : ∀ s t (h : s ≤ t), (g t).comp (T.diagramTransition h) = g s)

open scoped Classical in
/-- **The universal property of the diagram coalgebra.** A family of coalgebra maps out of the
stages, compatible with the transition maps, induces a coalgebra map out of `A(D,T)`. -/
noncomputable def liftDiagramCoalgebra : T.DiagramCoalgebra →ₗc[K] C :=
  Module.DirectLimit.liftCoalgHom (C := T.DiagramStage) (fun _ _ h ↦ T.diagramTransition h) g hg

/-- The coalgebra map induced by compatible stage maps restricts to them on each stage. -/
@[simp]
theorem liftDiagramCoalgebra_comp_toDiagramCoalgebra (s : Finset D) :
    (T.liftDiagramCoalgebra g hg).comp (T.toDiagramCoalgebra s) = g s := by
  classical
  exact Module.DirectLimit.liftCoalgHom_comp_ofCoalgHom (C := T.DiagramStage)
    (fun _ _ h ↦ T.diagramTransition h) g hg s

/-- The coalgebra map induced by compatible stage maps, evaluated on the image of a stage. -/
@[simp]
theorem liftDiagramCoalgebra_toDiagramCoalgebra_apply (s : Finset D) (φ : T.DiagramStage s) :
    T.liftDiagramCoalgebra g hg (T.toDiagramCoalgebra s φ) = g s φ :=
  CoalgHom.congr_fun (T.liftDiagramCoalgebra_comp_toDiagramCoalgebra g hg s) φ

end Lift

/-- Coalgebra maps out of the diagram coalgebra agree when they agree on every stage. -/
@[ext]
theorem diagramCoalgebra_coalgHom_ext {C : Type*} [AddCommMonoid C] [Module K C] [Coalgebra K C]
    {φ ψ : T.DiagramCoalgebra →ₗc[K] C}
    (h : ∀ s, φ.comp (T.toDiagramCoalgebra s) = ψ.comp (T.toDiagramCoalgebra s)) : φ = ψ := by
  classical
  exact Module.DirectLimit.coalgHom_ext (C := T.DiagramStage)
    (fun _ _ h ↦ T.diagramTransition h) h

/-! ### The comodules of the vertices -/

/-- For a vertex `v ∈ s`, the right comodule over `End(T|s)^∨` on `T v` defined by the action of
`End(T|s)` through its component at `v`. -/
@[implicit_reducible]
noncomputable def diagramStageComodule {s : Finset D} {v : D} (hv : v ∈ s) :
    Comodule K (T.DiagramStage s) (T.obj v) :=
  Comodule.ofAlgebraAction (T.compatibleEndEval (S := (s : Set D)) ⟨v, hv⟩)

/-- The stage comodules are compatible with the transition maps: corestricting the comodule of
`T v` at the stage `s` along the transition map to a larger stage `t` gives its comodule at
`t`. -/
theorem lTensor_diagramTransition_comp_coact {s t : Finset D} (hst : s ≤ t) {v : D}
    (hv : v ∈ s) :
    (T.diagramTransition hst).toLinearMap.lTensor (T.obj v) ∘ₗ
        (T.diagramStageComodule hv).coact = (T.diagramStageComodule (hst hv)).coact := by
  -- `Comodule.corestrict_ofAlgebraAction` is stated for `ConvolutionDual` and
  -- `ConvolutionDual.coalgMap`, so the stage comodule is restated there. The final `exact` uses
  -- that `DiagramStage s` is by definition `ConvolutionDual K End(T|s)` and that
  -- `diagramTransition hst` is by definition `ConvolutionDual.coalgMap` of the restriction.
  let : Comodule K (ConvolutionDual K (T.compatibleEnd (s : Set D) Set.univ)) (T.obj v) :=
    T.diagramStageComodule hv
  have hc := congrArg (·.coact) (Comodule.corestrict_ofAlgebraAction
    (T.compatibleEndRestrict (E := Set.univ) (E' := Set.univ) (Finset.coe_subset.2 hst)
      subset_rfl)
    (T.compatibleEndEval (S := (s : Set D)) ⟨v, hv⟩))
  rw [compatibleEndEval_comp_compatibleEndRestrict, Comodule.corestrict_coact,
    Comodule.corestrictCoact_eq_lTensor] at hc
  exact hc

/-- For an edge `f : a ⟶ b` between vertices of `s`, the map `T f` is a morphism of the stage
comodules. -/
theorem map_comp_diagramStageComodule_coact {s : Finset D} {a b : D} (f : a ⟶ b)
    (ha : a ∈ s) (hb : b ∈ s) :
    TensorProduct.map (T.map f).hom LinearMap.id ∘ₗ (T.diagramStageComodule ha).coact =
      (T.diagramStageComodule hb).coact ∘ₗ (T.map f).hom :=
  (Comodule.map_coact_ofAlgebraAction_iff _ _ _).2 fun x ↦
    T.map_comp_compatibleEndEval f (Set.mem_univ _) ha hb x

/-- Passing from the stage `s` to a larger stage `t` does not change the `A(D,T)`-coaction of
`T v`. -/
private theorem lTensor_comp_coact_of_le {s t : Finset D} (hst : s ≤ t) {v : D} (hv : v ∈ s) :
    (T.toDiagramCoalgebra s).toLinearMap.lTensor (T.obj v) ∘ₗ
        (T.diagramStageComodule hv).coact =
      (T.toDiagramCoalgebra t).toLinearMap.lTensor (T.obj v) ∘ₗ
        (T.diagramStageComodule (hst hv)).coact := by
  rw [← T.lTensor_diagramTransition_comp_coact hst hv, ← LinearMap.comp_assoc,
    ← LinearMap.lTensor_comp, ← T.toDiagramCoalgebra_comp_diagramTransition hst]
  simp only [CoalgHom.toLinearMap_eq_ofClass, CoalgHom.comp_toLinearMap]

/-- The right `A(D,T)`-comodule structure on the vertex module `T v`: the comodule of `T v` at
the stage `{v}`, corestricted along the canonical map to `A(D,T)`. It does not depend on the
stage (`Prefunctor.diagramComodule_coact`). -/
@[implicit_reducible]
noncomputable def diagramComodule (v : D) : Comodule K T.DiagramCoalgebra (T.obj v) :=
  letI := T.diagramStageComodule (Finset.mem_singleton_self v)
  Comodule.Corestrict (C := T.DiagramStage {v}) (T.toDiagramCoalgebra {v})

/-- **Finite-piece comodules.** For every stage `s` containing `v`, the coaction of `T v` is the
coaction of its comodule at the stage `s`, followed by the canonical map to `A(D,T)`. -/
theorem diagramComodule_coact {s : Finset D} {v : D} (hv : v ∈ s) :
    (T.diagramComodule v).coact =
      (T.toDiagramCoalgebra s).toLinearMap.lTensor (T.obj v) ∘ₗ
        (T.diagramStageComodule hv).coact := by
  classical
  let := T.diagramStageComodule (Finset.mem_singleton_self v)
  -- `diagramComodule v` is the corestriction of the comodule at the stage `{v}`.
  rw [diagramComodule, Comodule.corestrict_coact, Comodule.corestrictCoact_eq_lTensor]
  exact (T.lTensor_comp_coact_of_le Finset.subset_union_left _).trans
    (T.lTensor_comp_coact_of_le (Finset.subset_union_right (s₁ := {v})) hv).symm

/-- **Edges are colinear.** For every edge `f : a ⟶ b`, the map `T f` commutes with the
`A(D,T)`-coactions of `T a` and `T b`. -/
theorem map_comp_diagramComodule_coact {a b : D} (f : a ⟶ b) :
    TensorProduct.map (T.map f).hom LinearMap.id ∘ₗ (T.diagramComodule a).coact =
      (T.diagramComodule b).coact ∘ₗ (T.map f).hom := by
  classical
  have ha : a ∈ ({a, b} : Finset D) := Finset.mem_insert_self a _
  have hb : b ∈ ({a, b} : Finset D) := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  rw [T.diagramComodule_coact ha, T.diagramComodule_coact hb, LinearMap.comp_assoc,
    ← T.map_comp_diagramStageComodule_coact f ha hb, ← LinearMap.comp_assoc,
    ← LinearMap.comp_assoc]
  congr 1
  rw [LinearMap.map_comp_lTensor, LinearMap.lTensor_comp_map, LinearMap.comp_id,
    LinearMap.id_comp]

/-! ### The lift of `T` to comodules -/

/-- **The canonical lift.** The lift of `T` to the finite right comodules over the
diagram coalgebra: a vertex `v` goes to `T v` with the coaction `diagramComodule T v`, and an edge
`f` to the comodule morphism `T f`. -/
@[expose] noncomputable def diagramLift :
    D ⥤q FGComoduleCat.{u', max u w u', w} K T.DiagramCoalgebra where
  obj v :=
    letI := T.diagramComodule v
    FGComoduleCat.of (T.obj v)
  map {a b} f :=
    letI := T.diagramComodule a
    letI := T.diagramComodule b
    FGComoduleCat.ofHom
      { toLinearMap := (T.map f).hom
        map_coact := T.map_comp_diagramComodule_coact f }

/-- The comodule attached to a vertex `v` has the coaction `diagramComodule T v`. -/
@[simp]
theorem coact_diagramLift_obj (v : D) :
    Comodule.coact (R := K) (C := T.DiagramCoalgebra) (M := T.diagramLift.obj v) =
      (T.diagramComodule v).coact :=
  (rfl)

/-- The comodule morphism attached to an edge `f` acts as `T f`. -/
@[simp]
theorem diagramLift_map_apply {a b : D} (f : a ⟶ b) (x : T.diagramLift.obj a) :
    T.diagramLift.map f x = (T.map f).hom x :=
  (rfl)

/-- Forgetting the coactions of the lift of `T` recovers `T`, on underlying types and
functions. -/
theorem diagramLift_comp_forget :
    T.diagramLift ⋙q
        (forget (FGComoduleCat.{u', max u w u', w} K T.DiagramCoalgebra)).toPrefunctor =
      T ⋙q (forget (ModuleCat.{w} K)).toPrefunctor :=
  (rfl)

/-- **Invertible edges lift to isomorphisms.** If the map representing an edge `f` is an
isomorphism, then so is the comodule morphism attached to `f`. -/
theorem isIso_diagramLift_map {a b : D} (f : a ⟶ b) [IsIso (T.map f)] :
    IsIso (T.diagramLift.map f) := by
  -- Reflect the isomorphism `T f` through the forgetful functor of all comodules, then through
  -- the fully faithful inclusion of finite comodules. The underlying function of the lifted
  -- morphism is `T f` by definition (`diagramLift_map_apply`): `FGComoduleCat.ofHom`,
  -- `FGComoduleCat.incl` and the forgetful functors keep the underlying linear map.
  have : IsIso ((forget (ComoduleCat.{u', max u w u', w} K T.DiagramCoalgebra)).map
      (FGComoduleCat.incl.map (T.diagramLift.map f))) :=
    inferInstanceAs (IsIso ((forget (ModuleCat.{w} K)).map (T.map f)))
  have : IsIso (FGComoduleCat.incl.map (T.diagramLift.map f)) :=
    isIso_of_reflects_iso _ (forget _)
  exact isIso_of_reflects_iso _ FGComoduleCat.incl

/-! ### Generation by the vertices -/

/-- A matrix coefficient of the comodule of `T v` at a stage `s` evaluates at a compatible
family `a` by applying the component of `a` at `v` and then the functional. -/
theorem diagramStage_matrixCoefficient_apply {s : Finset D} {v : D} (hv : v ∈ s)
    (φ : Module.Dual K (T.obj v)) (y : T.obj v) (a : T.compatibleEnd (s : Set D) Set.univ) :
    (letI := T.diagramStageComodule hv
     (Comodule.matrixCoefficient (C := T.DiagramStage s) φ y).ofConv a) =
      φ (T.compatibleEndEval ⟨v, hv⟩ a y) := by
  -- The stage is by definition the convolution dual of `End(T|s)`, where the evaluation lemmas
  -- are stated.
  let : Comodule K (ConvolutionDual K (T.compatibleEnd (s : Set D) Set.univ)) (T.obj v) :=
    T.diagramStageComodule hv
  have hc := LinearMap.apply_matrixCoefficient
    (ConvolutionDual.evalAlgEquiv K (T.compatibleEnd (s : Set D) Set.univ) a).ofConv φ y
  rw [ConvolutionDual.evalAlgEquiv_apply_apply, Comodule.coactComponent_apply] at hc
  exact hc.trans (congrArg φ (Comodule.tensorComponent_ofAlgebraAction _ a y))

/-- The matrix coefficients of the comodule of `T v` over `A(D,T)` are the images of its
matrix coefficients at any stage containing `v`. -/
theorem matrixCoefficient_diagramComodule {s : Finset D} {v : D} (hv : v ∈ s)
    (φ : Module.Dual K (T.obj v)) (y : T.obj v) :
    (letI := T.diagramComodule v
     Comodule.matrixCoefficient (C := T.DiagramCoalgebra) φ y) =
      T.toDiagramCoalgebra s
        (letI := T.diagramStageComodule hv
         Comodule.matrixCoefficient (C := T.DiagramStage s) φ y) := by
  let := T.diagramStageComodule hv
  have hc := CoalgHom.matrixCoefficient_corestrict (T.toDiagramCoalgebra s) φ y
  simpa only [Comodule.matrixCoefficient_def, Comodule.corestrict_coact_apply,
    ← LinearMap.lTensor_def, ← LinearMap.comp_apply, ← T.diagramComodule_coact hv] using hc

/-- **Coefficient generation.** The matrix coefficients of the vertex comodules `T v` span the
diagram coalgebra `A(D,T)`. -/
theorem iSup_matrixCoefficientSubmodule_diagramComodule_eq_top :
    (⨆ v, letI := T.diagramComodule v
      Comodule.matrixCoefficientSubmodule (R := K) (C := T.DiagramCoalgebra) (M := T.obj v)) =
      ⊤ := by
  by_contra hn
  obtain ⟨f, hf, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  have hcoeff (v : D) (φ : Module.Dual K (T.obj v)) (y : T.obj v) :
      f (letI := T.diagramComodule v
        Comodule.matrixCoefficient (C := T.DiagramCoalgebra) φ y) = 0 := by
    let := T.diagramComodule v
    exact (Submodule.mem_bot K).1 (hzero ▸ Submodule.mem_map_of_mem (Submodule.mem_iSup_of_mem v
      (Comodule.matrixCoefficient_mem_submodule (C := T.DiagramCoalgebra) φ y)))
  apply hf
  ext c
  obtain ⟨s, x, rfl⟩ := T.exists_toDiagramCoalgebra_eq c
  -- The functional `f` restricted to the stage `s` is evaluation at some `a ∈ End(T|s)`. It
  -- kills every coefficient of every `T v` with `v ∈ s`, so every component of `a` vanishes.
  obtain ⟨a, ha⟩ := (ConvolutionDual.evalAlgEquiv K
    (T.compatibleEnd (s : Set D) Set.univ)).surjective
      (WithConv.toConv (f.comp (T.toDiagramCoalgebra s).toLinearMap))
  have heval (z : T.DiagramStage s) : z.ofConv a = f (T.toDiagramCoalgebra s z) :=
    (ConvolutionDual.evalAlgEquiv_apply_apply K _ a z).symm.trans
      (congrArg (fun e ↦ e.ofConv z) ha)
  have hazero : a = 0 := by
    refine Subtype.ext (funext fun ⟨v, hv⟩ ↦ LinearMap.ext fun y ↦ ?_)
    refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ ↦ ?_
    have hc := heval (letI := T.diagramStageComodule hv
      Comodule.matrixCoefficient (C := T.DiagramStage s) φ y)
    rw [diagramStage_matrixCoefficient_apply, ← T.matrixCoefficient_diagramComodule hv,
      hcoeff] at hc
    rwa [← compatibleEndEval_apply]
  rw [← heval, hazero, map_zero, LinearMap.zero_apply]

/-- **Nori's diagram category is generated by the vertices.** Every finite comodule over the
diagram coalgebra `A(D,T)` is a quotient of a subobject of a finite direct sum of copies of
`⨁_{v ∈ s} T v`, for some finite set `s` of vertices, with the coactions of the canonical lift
`Prefunctor.diagramLift`. -/
theorem exists_subquotientHull_diagramLift
    (M : FGComoduleCat.{u', max u w u', w} K T.DiagramCoalgebra) :
    ∃ s : Finset D, subquotientHull (⨁ fun v : s ↦ T.diagramLift.obj v) M := by
  -- The coefficients of the lifted vertex `T.diagramLift.obj v` are those of the comodule
  -- `T.diagramComodule v`: the lift is `FGComoduleCat.of (T.obj v)` with this coaction.
  have hlift (v : D) : (letI := T.diagramComodule v
      Comodule.matrixCoefficientSubmodule (R := K) (C := T.DiagramCoalgebra) (M := T.obj v)) =
      Comodule.matrixCoefficientSubmodule (R := K) (C := T.DiagramCoalgebra)
        (M := T.diagramLift.obj v) :=
    (rfl)
  obtain ⟨s, hs⟩ := ((Submodule.fg_iff_compact _).1 (Module.Finite.iff_fg.1 inferInstance)
    ).exists_finset_of_le_iSup _
      ((le_top (a := Comodule.matrixCoefficientSubmodule (R := K) (C := T.DiagramCoalgebra)
        (M := M))).trans T.iSup_matrixCoefficientSubmodule_diagramComodule_eq_top.ge)
  refine ⟨s, FGComoduleCat.subquotientHull_iff_matrixCoefficientSubmodule_le.2 <|
    hs.trans <| iSup₂_le fun v hv ↦ ?_⟩
  rw [hlift]
  exact FGComoduleCat.matrixCoefficientSubmodule_le_of_epi
    (biproduct.π (fun v : s ↦ T.diagramLift.obj v) ⟨v, hv⟩)

end Prefunctor

namespace CategoryTheory.ReflPrefunctor

variable {K : Type u'} [Field K] {D : Type u} [ReflQuiver.{v} D] (T : D ⥤rq ModuleCat.{w} K)
  [∀ v, Module.Finite K (T.obj v)]

/-- **The canonical lift of a diagram representation.** For a representation `T` of a diagram, the
lift `Prefunctor.diagramLift` sends each distinguished identity edge to an identity, so it is a
representation of the diagram in the finite right comodules over `A(D,T)`. -/
noncomputable def diagramLift :
    D ⥤rq FGComoduleCat.{u', max u w u', w} K T.DiagramCoalgebra where
  toPrefunctor := T.toPrefunctor.diagramLift
  map_id v := by
    ext x
    exact congr($(T.map_id v).hom x)

@[simp]
theorem toPrefunctor_diagramLift : T.diagramLift.toPrefunctor = T.toPrefunctor.diagramLift :=
  (rfl)

end CategoryTheory.ReflPrefunctor
