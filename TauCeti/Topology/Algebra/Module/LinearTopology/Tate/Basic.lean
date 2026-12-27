/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.LinearTopology.Tate.DiscreteDual
public import TauCeti.Topology.Algebra.Module.LinearTopology.Tate.Lattice
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import TauCeti.Topology.Algebra.LinearTopology

/-!
# Tate modules

Let `R` be a commutative ring. An *elementary Tate module* over `R` is a topological module
isomorphic to `P × Q*`, where `P` and `Q` are discrete projective modules and `Q*` is the dual of
`Q` with the topology of pointwise evaluation (`TauCeti.DiscreteDual`). A *Tate module* is a
topological direct summand of an elementary one. The basic example is the module `R((t))` of
Laurent series, the product of the discrete free module `t⁻¹ R[t⁻¹]` and the dual `R⟦t⟧` of a free
module. Over a field, Tate modules are the locally linearly compact vector spaces of Lefschetz.

Drinfeld introduced Tate modules over rings as the infinite-dimensional analogue of finitely
generated projective modules, and showed that they can be glued along faithfully flat maps of the
coefficient ring `R`.

The main result of this file is that a Tate module has a basis of neighbourhoods of zero consisting
of lattices in the sense of `Submodule.IsTateLattice`. The properties of Tate modules are deduced
from the case of `(I →₀ R) × (J →₀ R)*`, of which every Tate module is a retract. That reduction
also shows that `TauCeti.IsTate` does not depend on the universe in which `P` and `Q` are taken. For
`TauCeti.IsElementaryTate` this holds because `P` and `Q` embed into sets built from `M` and `R`
(`TauCeti.isElementaryTate_of_equiv_prod`).

## Main definitions

* `TauCeti.IsElementaryTate R M`: `M` is isomorphic to `P × Q*` for discrete projective `P`, `Q`.
* `TauCeti.IsTate R M`: `M` is a retract of an elementary Tate module by continuous linear
  maps, that is, a topological direct summand of it.

## Main results

* `TauCeti.isElementaryTate_iff`, `TauCeti.isElementaryTate_of_equiv_prod`: recognizing elementary
  Tate modules, and taking them apart.
* `TauCeti.isElementaryTate_of_discrete`, `TauCeti.isElementaryTate_discreteDual`,
  `TauCeti.IsElementaryTate.prod`: discrete projective modules, their duals, and products of two
  elementary Tate modules are elementary Tate modules.
* `TauCeti.IsTate.exists_free_retract`: a Tate module is a retract of
  `(I →₀ R) × (J →₀ R)*`.
* `TauCeti.IsTate.of_retract`: retracts of Tate modules are Tate modules. Products of two Tate
  modules are Tate modules too.
* `TauCeti.IsTate.t2Space`, `TauCeti.IsTate.isLinearTopology`,
  `TauCeti.IsTate.completeSpace`: a Tate module is Hausdorff and complete, and its topology is
  linear.
* `TauCeti.IsTate.hasBasis_isTateLattice`: the lattices form a basis of neighbourhoods of
  zero.
* `TauCeti.isTate_iff_projective`: a discrete module is a Tate module exactly when it is
  projective.

## References

* V. Drinfeld, *Infinite-dimensional vector bundles in algebraic geometry: an introduction*, §3.
-/

public section

open Filter Topology

universe u v

namespace TauCeti

section Defs

variable (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M] [TopologicalSpace M]

/-- A topological `R`-module is an **elementary Tate module** when it is isomorphic to `P × Q*` for
discrete projective modules `P` and `Q`. By `TauCeti.isElementaryTate_of_equiv_prod` the universe of
`P` and `Q` does not matter. -/
def IsElementaryTate : Prop :=
  ∃ (P Q : Type (max u v)) (_ : AddCommGroup P) (_ : Module R P) (_ : TopologicalSpace P)
    (_ : AddCommGroup Q) (_ : Module R Q), DiscreteTopology P ∧ Module.Projective R P ∧
      Module.Projective R Q ∧ Nonempty (M ≃L[R] P × DiscreteDual R Q)

/-- A topological `R`-module is a **Tate module** when it is a topological direct summand of an
elementary Tate module, that is, a retract of it by continuous linear maps. By
`TauCeti.isTate_of_retract_prod` the universe of the elementary Tate module does not
matter. -/
class IsTate : Prop where
  /-- A Tate module is a retract of an elementary Tate module. -/
  exists_retract : ∃ (E : Type (max u v)) (_ : AddCommGroup E) (_ : Module R E)
    (_ : TopologicalSpace E) (i : M →L[R] E) (r : E →L[R] M),
      IsElementaryTate R E ∧ r ∘L i = .id R M

end Defs

section FreeRetract

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M] [TopologicalSpace M]

/-- A continuous linear map on a product with second factor `(J →₀ R)*` maps the functionals which
vanish on suitable finitely many basis vectors into a given neighbourhood of zero. -/
private theorem exists_finite_forall_mem_dualAnnihilator {E J : Type*} [AddCommGroup E]
    [Module R E] [TopologicalSpace E] (r : E × DiscreteDual R (J →₀ R) →L[R] M) {V : Set M}
    (hV : V ∈ 𝓝 0) :
    ∃ s : Set J, s.Finite ∧
      ∀ g ∈ DiscreteDual.dualAnnihilator (Finsupp.supported R R s), r (0, g) ∈ V := by
  have h : {g | r (0, g) ∈ V} ∈ 𝓝 (0 : DiscreteDual R (J →₀ R)) :=
    (r.continuous.comp (.prodMk_right 0)).continuousAt.preimage_mem_nhds
      (by simpa [← Prod.zero_eq_mk] using hV)
  exact DiscreteDual.hasBasis_nhds_zero_finsupp.mem_iff.mp h

/-- A linear map on a product with second factor `(J →₀ R)*` which vanishes on the functionals
vanishing on the basis vectors in the range of `b` does not change when a functional is restricted
to these basis vectors and extended by zero. -/
private theorem apply_dualMap_lcomapDomain_dualMap_lmapDomain {E J J' : Type*} [AddCommGroup E]
    [Module R E] [TopologicalSpace E] {r : E × DiscreteDual R (J →₀ R) →L[R] M} {b : J' → J}
    (hb : Function.Injective b)
    (hr : ∀ g ∈ DiscreteDual.dualAnnihilator (Finsupp.supported R R (Set.range b)), r (0, g) = 0)
    (p : E) (f : DiscreteDual R (J →₀ R)) :
    r (p, DiscreteDual.dualMap (Finsupp.lcomapDomain b hb)
      (DiscreteDual.dualMap (Finsupp.lmapDomain R R b) f)) = r (p, f) := by
  rw [← sub_eq_zero, ← map_sub, Prod.mk_sub_mk, sub_self]
  exact hr _ (DiscreteDual.dualMap_lcomapDomain_dualMap_lmapDomain_sub_mem_dualAnnihilator hb f)

/-- The index sets of a retract of the elementary Tate module `(I →₀ R) × (J →₀ R)*` can be
replaced by sets in the universe of the retract. -/
private theorem exists_shrink_retract {I J : Type*} [TopologicalSpace (I →₀ R)]
    [DiscreteTopology (I →₀ R)] (i : M →L[R] (I →₀ R) × DiscreteDual R (J →₀ R))
    (r : (I →₀ R) × DiscreteDual R (J →₀ R) →L[R] M) (h : r ∘L i = .id R M) :
    ∃ (I' J' : Type v) (_ : TopologicalSpace (I' →₀ R)) (_ : DiscreteTopology (I' →₀ R))
      (i' : M →L[R] (I' →₀ R) × DiscreteDual R (J' →₀ R))
      (r' : (I' →₀ R) × DiscreteDual R (J' →₀ R) →L[R] M), r' ∘L i' = .id R M := by
  classical
  have hi : IsEmbedding i :=
    (ContinuousLinearMap.leftInverse_of_comp h).isEmbedding r.continuous i.continuous
  have := hi.isInducing.isTopologicalAddGroup i
  have := hi.t2Space
  have : IsLinearTopology R M := hi.isInducing.isLinearTopology (f := i.toLinearMap)
  -- `I'` consists of the indices which occur in the first component of a vector of `M`.
  let A : Set I := ⋃ m : M, (i m).1.support
  -- `J'` contains, for every open submodule `U`, enough indices to control `r` modulo `U`.
  have hF (U : {U : Submodule R M // IsOpen (U : Set M)}) : ∃ s : Set J, s.Finite ∧
      ∀ g ∈ DiscreteDual.dualAnnihilator (Finsupp.supported R R s), r (0, g) ∈ U.val :=
    exists_finite_forall_mem_dualAnnihilator r (U.property.mem_nhds U.val.zero_mem)
  choose F hFfin hF using hF
  let B : Set J := ⋃ U, F U
  have hFsmall (U) : Small.{v} (F U) := have := (hFfin U).to_subtype; Countable.toSmall _
  have : Small.{v} A := @small_iUnion _ _ (small_self M) _ fun _ ↦ Countable.toSmall _
  have : Small.{v} B := @small_iUnion _ _ (small_self _) _ hFsmall
  let a : Shrink.{v} A → I := fun x ↦ ((equivShrink A).symm x : I)
  let b : Shrink.{v} B → J := fun x ↦ ((equivShrink B).symm x : J)
  have ha : Function.Injective a := Subtype.val_injective.comp (equivShrink A).symm.injective
  have hb : Function.Injective b := Subtype.val_injective.comp (equivShrink B).symm.injective
  have ha' {x : I} (hx : x ∈ A) : x ∈ Set.range a := ⟨equivShrink A ⟨x, hx⟩, by simp [a]⟩
  have hb' : B ⊆ Set.range b := fun x hx ↦ ⟨equivShrink B ⟨x, hx⟩, by simp [b]⟩
  let _ : TopologicalSpace (Shrink.{v} A →₀ R) := ⊥
  have : DiscreteTopology (Shrink.{v} A →₀ R) := ⟨rfl⟩
  refine ⟨Shrink.{v} A, Shrink.{v} B, inferInstance, inferInstance,
    (ContinuousLinearMap.prodMap ⟨Finsupp.lcomapDomain a ha, continuous_of_discreteTopology⟩
      (DiscreteDual.dualMap (Finsupp.lmapDomain R R b))) ∘L i,
    r ∘L (ContinuousLinearMap.prodMap ⟨Finsupp.lmapDomain R R a, continuous_of_discreteTopology⟩
      (DiscreteDual.dualMap (Finsupp.lcomapDomain b hb))), ?_⟩
  ext m
  have h₁ : Finsupp.mapDomain a (Finsupp.comapDomain a (i m).1 ha.injOn) = (i m).1 :=
    Finsupp.mapDomain_comapDomain a ha _ fun x hx ↦ ha' (Set.mem_iUnion.mpr ⟨m, hx⟩)
  -- The second component changes by a functional which `r` cannot see.
  have h₂ : ∀ g ∈ DiscreteDual.dualAnnihilator (Finsupp.supported R R (Set.range b)),
      r (0, g) = 0 := fun g hg ↦ by
    refine ((IsLinearTopology.hasBasis_open_submodule R).specializes_iff.mpr fun U hU ↦ ?_).eq
    have hFb : F ⟨U, hU⟩ ⊆ Set.range b := (Set.subset_iUnion F _).trans hb'
    exact hF ⟨U, hU⟩ _ (DiscreteDual.dualAnnihilator_anti (Finsupp.supported_mono hFb) hg)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map,
    ContinuousLinearMap.coe_mk', Finsupp.lcomapDomain_apply, Finsupp.lmapDomain_apply, h₁,
    ContinuousLinearMap.id_apply, apply_dualMap_lcomapDomain_dualMap_lmapDomain hb h₂,
    Prod.mk.eta]
  exact ContinuousLinearMap.leftInverse_of_comp h m

/-- A retract of `P × Q*`, for discrete projective modules `P` and `Q` in any universes, is
a retract of such a module with `P` and `Q` free on sets in the universe of `M`. -/
private theorem exists_free_retract {P Q : Type*} [AddCommGroup P] [Module R P] [TopologicalSpace P]
    [DiscreteTopology P] [Module.Projective R P] [AddCommGroup Q] [Module R Q]
    [Module.Projective R Q] (i : M →L[R] P × DiscreteDual R Q) (r : P × DiscreteDual R Q →L[R] M)
    (h : r ∘L i = .id R M) :
    ∃ (I J : Type v) (_ : TopologicalSpace (I →₀ R)) (_ : DiscreteTopology (I →₀ R))
      (i' : M →L[R] (I →₀ R) × DiscreteDual R (J →₀ R))
      (r' : (I →₀ R) × DiscreteDual R (J →₀ R) →L[R] M), r' ∘L i' = .id R M := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R P›
  obtain ⟨t, ht⟩ := Module.projective_def'.mp ‹Module.Projective R Q›
  let _ : TopologicalSpace (P →₀ R) := ⊥
  have : DiscreteTopology (P →₀ R) := ⟨rfl⟩
  refine exists_shrink_retract
    ((ContinuousLinearMap.prodMap ⟨s, continuous_of_discreteTopology⟩
      (DiscreteDual.dualMap (Finsupp.linearCombination R id))) ∘L i)
    (r ∘L (ContinuousLinearMap.prodMap ⟨Finsupp.linearCombination R id,
      continuous_of_discreteTopology⟩ (DiscreteDual.dualMap t))) ?_
  ext m
  have h₁ : Finsupp.linearCombination R id (s (i m).1) = (i m).1 := by
    rw [← LinearMap.comp_apply, hs, LinearMap.id_apply]
  have h₂ : DiscreteDual.dualMap t
      (DiscreteDual.dualMap (Finsupp.linearCombination R id) (i m).2) = (i m).2 := by
    rw [← ContinuousLinearMap.comp_apply, ← DiscreteDual.dualMap_comp, ht, DiscreteDual.dualMap_id,
      ContinuousLinearMap.id_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map,
    ContinuousLinearMap.coe_mk', h₁, h₂, ContinuousLinearMap.id_apply]
  exact ContinuousLinearMap.leftInverse_of_comp h m

end FreeRetract

section Elementary

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M] [TopologicalSpace M]

/-- A topological module is an elementary Tate module exactly when it is isomorphic to `P × Q*` for
discrete projective modules `P` and `Q`. To show that a module is an elementary Tate module, use
`TauCeti.isElementaryTate_of_equiv_prod`, which allows `P` and `Q` in any universes. -/
theorem isElementaryTate_iff : IsElementaryTate R M ↔
    ∃ (P Q : Type (max u v)) (_ : AddCommGroup P) (_ : Module R P) (_ : TopologicalSpace P)
      (_ : AddCommGroup Q) (_ : Module R Q), DiscreteTopology P ∧ Module.Projective R P ∧
        Module.Projective R Q ∧ Nonempty (M ≃L[R] P × DiscreteDual R Q) :=
  Iff.rfl

/-- A topological module isomorphic to `P × Q*`, for discrete projective modules `P` and `Q` in any
universes, is an elementary Tate module. -/
theorem isElementaryTate_of_equiv_prod {P Q : Type*} [AddCommGroup P] [Module R P]
    [TopologicalSpace P] [DiscreteTopology P] [Module.Projective R P] [AddCommGroup Q] [Module R Q]
    [Module.Projective R Q] (e : M ≃L[R] P × DiscreteDual R Q) : IsElementaryTate R M := by
  -- `P` embeds into `M`, and `Q` embeds into the functions on `Q*`, hence into those on `M`.
  have hP : Small.{v} P := small_of_injective (f := fun p ↦ e.symm (p, 0)) fun p p' h ↦ by
    simpa using h
  have hP' : Small.{max u v} P := small_lift P
  have hQ : Small.{max u v} Q :=
    small_of_injective (β := M → R) (f := fun q m ↦ (e m).2 q) fun q q' h ↦ by
      refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff R _).mp fun φ ↦ ?_)
      have := congr_fun h (e.symm (0, (DiscreteDual.linearEquiv R Q).symm φ))
      simpa [sub_eq_zero] using this
  let _ : TopologicalSpace (Shrink.{max u v} P) := ⊥
  have : DiscreteTopology (Shrink.{max u v} P) := ⟨rfl⟩
  let eP : P ≃L[R] Shrink.{max u v} P :=
    { (Shrink.linearEquiv R P).symm with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  exact isElementaryTate_iff.mpr ⟨Shrink.{max u v} P, Shrink.{max u v} Q, _, _, _, _, _,
    inferInstance, inferInstance, inferInstance,
    ⟨e.trans (eP.prodCongr (DiscreteDual.dualMapEquiv (Shrink.linearEquiv R Q)))⟩⟩

/-- A topological module isomorphic to an elementary Tate module is an elementary Tate module. -/
theorem IsElementaryTate.of_equiv {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]
    (hN : IsElementaryTate R N) (e : M ≃L[R] N) : IsElementaryTate R M := by
  obtain ⟨P, Q, _, _, _, _, _, _, _, _, ⟨e'⟩⟩ := isElementaryTate_iff.mp hN
  exact isElementaryTate_of_equiv_prod (e.trans e')

/-- A retract of `P × Q*`, for discrete projective modules `P` and `Q` in any universes, is a Tate
module. -/
theorem isTate_of_retract_prod {P Q : Type*} [AddCommGroup P] [Module R P]
    [TopologicalSpace P] [DiscreteTopology P] [Module.Projective R P] [AddCommGroup Q] [Module R Q]
    [Module.Projective R Q] (i : M →L[R] P × DiscreteDual R Q) (r : P × DiscreteDual R Q →L[R] M)
    (h : r ∘L i = .id R M) : IsTate R M := by
  obtain ⟨I, J, _, _, i', r', h'⟩ := exists_free_retract i r h
  exact ⟨(I →₀ R) × DiscreteDual R (J →₀ R), _, _, _, i', r',
    isElementaryTate_of_equiv_prod (.refl R _), h'⟩

/-- An elementary Tate module is a Tate module. -/
theorem IsElementaryTate.isTate (h : IsElementaryTate R M) : IsTate R M := by
  obtain ⟨P, Q, _, _, _, _, _, _, _, _, ⟨e⟩⟩ := h
  exact isTate_of_retract_prod (e : M →L[R] P × DiscreteDual R Q) e.symm (by ext; simp)

variable (R M) in
/-- A Tate module is a retract of `(I →₀ R) × (J →₀ R)*` for sets `I` and `J` in its own universe,
where `I →₀ R` is discrete. -/
theorem IsTate.exists_free_retract [IsTate R M] :
    ∃ (I J : Type v) (_ : TopologicalSpace (I →₀ R)) (_ : DiscreteTopology (I →₀ R))
      (i : M →L[R] (I →₀ R) × DiscreteDual R (J →₀ R))
      (r : (I →₀ R) × DiscreteDual R (J →₀ R) →L[R] M), r ∘L i = .id R M := by
  obtain ⟨E, _, _, _, i, r, ⟨P, Q, _, _, _, _, _, _, _, _, ⟨e⟩⟩, h⟩ :=
    IsTate.exists_retract (R := R) (M := M)
  refine TauCeti.exists_free_retract ((e : E →L[R] P × DiscreteDual R Q) ∘L i) (r ∘L e.symm) ?_
  ext m
  simpa using ContinuousLinearMap.leftInverse_of_comp h m

/-- A retract of a Tate module by continuous linear maps is a Tate module. -/
theorem IsTate.of_retract {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]
    [IsTate R N] (i : M →L[R] N) (r : N →L[R] M) (h : r ∘L i = .id R M) :
    IsTate R M := by
  obtain ⟨I, J, _, _, i', r', h'⟩ := IsTate.exists_free_retract R N
  refine isTate_of_retract_prod (i' ∘L i) (r ∘L r') ?_
  ext m
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.leftInverse_of_comp h' (i m)]
  exact ContinuousLinearMap.leftInverse_of_comp h m

/-- A topological module isomorphic to a Tate module is a Tate module. -/
theorem IsTate.of_equiv {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]
    [IsTate R N] (e : M ≃L[R] N) : IsTate R M :=
  .of_retract (e : M →L[R] N) e.symm (by ext; simp)

/-- The dual of a discrete projective module is an elementary Tate module. -/
theorem isElementaryTate_discreteDual (R Q : Type*) [CommRing R] [AddCommGroup Q] [Module R Q]
    [Module.Projective R Q] : IsElementaryTate R (DiscreteDual R Q) :=
  isElementaryTate_of_equiv_prod (P := PUnit.{1}) (ContinuousLinearEquiv.uniqueProd R _ _).symm

/-- A discrete projective module is an elementary Tate module. -/
theorem isElementaryTate_of_discrete [DiscreteTopology M] [Module.Projective R M] :
    IsElementaryTate R M :=
  let _ : Unique (DiscreteDual R PUnit.{1}) := uniqueOfSubsingleton 0
  isElementaryTate_of_equiv_prod (Q := PUnit.{1})
    (ContinuousLinearEquiv.prodUnique R M _).symm

/-- The product of two elementary Tate modules is an elementary Tate module, since
`(P × Q*) × (P' × Q'*) ≃ (P × P') × (Q × Q')*`. -/
theorem IsElementaryTate.prod {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]
    (hM : IsElementaryTate R M) (hN : IsElementaryTate R N) : IsElementaryTate R (M × N) := by
  obtain ⟨P, Q, _, _, _, _, _, _, _, _, ⟨e⟩⟩ := isElementaryTate_iff.mp hM
  obtain ⟨P', Q', _, _, _, _, _, _, _, _, ⟨e'⟩⟩ := isElementaryTate_iff.mp hN
  exact isElementaryTate_of_equiv_prod ((e.prodCongr e').trans
    ((ContinuousLinearEquiv.prodProdProdComm R P (DiscreteDual R Q) P' (DiscreteDual R Q')).trans
      ((ContinuousLinearEquiv.refl R _).prodCongr (DiscreteDual.prodEquiv Q').symm)))

instance (R Q : Type*) [CommRing R] [AddCommGroup Q] [Module R Q] [Module.Projective R Q] :
    IsTate R (DiscreteDual R Q) :=
  (isElementaryTate_discreteDual R Q).isTate

end Elementary

section Properties

variable (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]

/-- A Tate module embeds, with the induced topology, into a module `(I →₀ R) × (J →₀ R)*`. -/
private theorem IsTate.exists_isEmbedding [TopologicalSpace M] [IsTate R M] :
    ∃ (I J : Type v) (_ : TopologicalSpace (I →₀ R)) (_ : DiscreteTopology (I →₀ R))
      (i : M →ₗ[R] (I →₀ R) × DiscreteDual R (J →₀ R)), IsEmbedding i := by
  obtain ⟨I, J, t, ht, i, r, h⟩ := IsTate.exists_free_retract R M
  exact ⟨I, J, t, ht, i,
    (ContinuousLinearMap.leftInverse_of_comp h).isEmbedding r.continuous i.continuous⟩

/-- Addition and negation of a Tate module are continuous. -/
theorem IsTate.isTopologicalAddGroup [TopologicalSpace M] [IsTate R M] :
    IsTopologicalAddGroup M := by
  obtain ⟨_, _, _, _, i, hi⟩ := IsTate.exists_isEmbedding R M
  exact hi.isInducing.isTopologicalAddGroup i

/-- A Tate module is Hausdorff. -/
theorem IsTate.t2Space [TopologicalSpace M] [IsTate R M] : T2Space M := by
  obtain ⟨_, _, _, _, _, hi⟩ := IsTate.exists_isEmbedding R M
  exact hi.t2Space

/-- The topology of a Tate module is linear. -/
instance IsTate.isLinearTopology [TopologicalSpace M] [IsTate R M] :
    IsLinearTopology R M := by
  obtain ⟨_, _, _, _, _, hi⟩ := IsTate.exists_isEmbedding R M
  exact hi.isInducing.isLinearTopology

/-- A Tate module is complete, for the uniform structure of its additive group. -/
theorem IsTate.completeSpace [UniformSpace M] [IsUniformAddGroup M] [IsTate R M] :
    CompleteSpace M := by
  obtain ⟨I, J, t, ht, i, r, h⟩ := IsTate.exists_free_retract R M
  obtain rfl : t = ⊥ := ht.eq_bot
  let _ : UniformSpace (I →₀ R) := ⊥
  have : IsUniformAddGroup (I →₀ R) := inferInstance
  have hri : Function.LeftInverse r i := ContinuousLinearMap.leftInverse_of_comp h
  have hi : IsUniformInducing i := AddMonoidHom.isUniformInducing_of_isInducing
    (hri.isEmbedding r.continuous i.continuous).isInducing
  exact (completeSpace_iff_isComplete_range hi).mpr
    (hri.isClosed_range r.continuous i.continuous).isComplete

end Properties

section Lattice

/-- In the dual of a free module, the functionals vanishing on finitely many basis vectors form a
lattice. -/
theorem DiscreteDual.isTateLattice_dualAnnihilator_supported {R J : Type*} [CommRing R] {s : Set J}
    (hs : s.Finite) : (dualAnnihilator (Finsupp.supported R R s)).IsTateLattice := by
  classical
  refine ⟨isOpen_dualAnnihilator (Finsupp.supported_eq_span_single R s ▸
    Submodule.fg_span (hs.image _)), fun U hU _ ↦ ?_⟩
  obtain ⟨t, ht, htU⟩ := hasBasis_nhds_zero_finsupp.mem_iff.mp (hU.mem_nhds U.zero_mem)
  -- Modulo `U`, the lattice is the image of the dual of the finite free module on `T = t \ s`.
  have : Finite ↑(t \ s) := ht.sdiff.to_subtype
  let ρ : (J →₀ R) →ₗ[R] (↑(t \ s) →₀ R) := Finsupp.lcomapDomain _ Subtype.val_injective
  have hρ {k : J} (hk : k ∉ t \ s) : ρ (.single k 1) = 0 :=
    Finsupp.comapDomain_single_of_notMem_range (by rwa [Subtype.range_coe]) _ _
  have hρ' (k : ↑(t \ s)) : ρ (.single k 1) = .single k 1 :=
    Finsupp.comapDomain_single _ _ _ _
  have : Module.Finite R (DiscreteDual R (↑(t \ s) →₀ R)) :=
    Module.Finite.equiv (linearEquiv R _).symm
  suffices (dualAnnihilator (Finsupp.supported R R s)).map U.mkQ =
      LinearMap.range (U.mkQ ∘ₗ (dualMap ρ).toLinearMap) from this ▸ Submodule.fg_range _
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun f hf ↦ ?_) ?_
  · refine ⟨dualMap (Finsupp.lmapDomain R R (↑)) f, (Submodule.Quotient.eq _).mpr
      (htU (mem_dualAnnihilator_supported.mpr fun k hk ↦ ?_))⟩
    by_cases hks : k ∈ s
    · simp [hρ (k := k) (by simp [hks]), mem_dualAnnihilator_supported.mp hf k hks]
    · simp [hρ' ⟨k, hk, hks⟩]
  · rintro _ ⟨g, rfl⟩
    refine ⟨dualMap ρ g, mem_dualAnnihilator_supported.mpr fun k hk ↦ ?_, rfl⟩
    simp [hρ (k := k) (by simp [hk])]

variable (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M] [TopologicalSpace M]

/-- In a Tate module the lattices form a basis of neighbourhoods of zero. In particular there are
lattices. -/
theorem IsTate.hasBasis_isTateLattice [IsTate R M] :
    (𝓝 (0 : M)).HasBasis (fun L : Submodule R M ↦ L.IsTateLattice) (fun L ↦ (L : Set M)) := by
  refine ⟨fun V ↦ ⟨fun hV ↦ ?_, fun ⟨L, hL, hLV⟩ ↦
    mem_of_superset (hL.isOpen.mem_nhds L.zero_mem) hLV⟩⟩
  obtain ⟨I, J, _, _, i, r, h⟩ := IsTate.exists_free_retract R M
  have := IsTate.isTopologicalAddGroup R M
  have hri := ContinuousLinearMap.leftInverse_of_comp h
  have hr : IsOpenMap r := (AddMonoidHom.isOpenQuotientMap_of_isQuotientMap
    (.of_inverse i.continuous r.continuous hri)).isOpenMap
  obtain ⟨s, hs, hsV⟩ := exists_finite_forall_mem_dualAnnihilator r hV
  refine ⟨_, ((Submodule.isTateLattice_iff_fg.mpr Submodule.fg_bot).prod
    (DiscreteDual.isTateLattice_dualAnnihilator_supported hs)).map r hr, ?_⟩
  rintro _ ⟨⟨p, g⟩, ⟨rfl, hg⟩, rfl⟩
  exact hsV g hg

end Lattice

section Constructions

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [AddCommGroup N] [Module R N] [TopologicalSpace N]

/-- The product of two Tate modules is a Tate module. -/
instance [IsTate R M] [IsTate R N] : IsTate R (M × N) := by
  obtain ⟨E, _, _, _, i, r, hE, h⟩ := IsTate.exists_retract (R := R) (M := M)
  obtain ⟨E', _, _, _, i', r', hE', h'⟩ := IsTate.exists_retract (R := R) (M := N)
  have := (hE.prod hE').isTate
  refine .of_retract (i.prodMap i') (r.prodMap r') (ContinuousLinearMap.ext fun m ↦ ?_)
  have h₁ := ContinuousLinearMap.leftInverse_of_comp h m.1
  have h₂ := ContinuousLinearMap.leftInverse_of_comp h' m.2
  simp [Prod.map, h₁, h₂]

/-- A discrete module is a Tate module exactly when it is projective. -/
theorem isTate_iff_projective [DiscreteTopology M] :
    IsTate R M ↔ Module.Projective R M := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨I, J, _, _, i, r, h⟩ := IsTate.exists_free_retract R M
    -- By continuity `r` only depends on finitely many coordinates of the second factor.
    obtain ⟨s, hs, hsr⟩ := exists_finite_forall_mem_dualAnnihilator r
      ((isOpen_discrete {(0 : M)}).mem_nhds (Set.mem_singleton _))
    have : Finite s := hs.to_subtype
    rw [← Subtype.range_coe (s := s)] at hsr
    have : Module.Projective R (DiscreteDual R (s →₀ R)) :=
      .of_equiv' (DiscreteDual.linearEquiv R _).symm
    -- Hence `M` is a retract of a projective module.
    refine .of_split (P := M) (M := (I →₀ R) × DiscreteDual R (s →₀ R))
      ((LinearMap.id.prodMap (DiscreteDual.dualMap (Finsupp.lmapDomain R R (↑))).toLinearMap) ∘ₗ
        i.toLinearMap)
      (r.toLinearMap ∘ₗ (LinearMap.id.prodMap
        (DiscreteDual.dualMap (Finsupp.lcomapDomain _ Subtype.val_injective)).toLinearMap)) ?_
    refine LinearMap.ext fun m ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, ContinuousLinearMap.coe_coe,
      LinearMap.id_apply, apply_dualMap_lcomapDomain_dualMap_lmapDomain Subtype.val_injective hsr,
      Prod.mk.eta]
    exact ContinuousLinearMap.leftInverse_of_comp h m
  · exact isElementaryTate_of_discrete.isTate

/-- Every open submodule of a product of two Tate modules contains a product of lattices `L₁ × L₂`.
In particular every lattice in the product is commensurable with a product of lattices, by
`Submodule.IsTateLattice.fg_map_mkQ`. -/
theorem exists_isTateLattice_prod_le [IsTate R M] [IsTate R N]
    {U : Submodule R (M × N)} (hU : IsOpen (U : Set (M × N))) :
    ∃ (L₁ : Submodule R M) (L₂ : Submodule R N),
      L₁.IsTateLattice ∧ L₂.IsTateLattice ∧ L₁.prod L₂ ≤ U := by
  have h := hU.mem_nhds U.zero_mem
  rw [Prod.zero_eq_mk, nhds_prod_eq] at h
  obtain ⟨⟨L₁, L₂⟩, ⟨h₁, h₂⟩, hL⟩ := ((IsTate.hasBasis_isTateLattice R M).prod
    (IsTate.hasBasis_isTateLattice R N)).mem_iff.mp h
  exact ⟨L₁, L₂, h₁, h₂, hL⟩

end Constructions

end TauCeti
