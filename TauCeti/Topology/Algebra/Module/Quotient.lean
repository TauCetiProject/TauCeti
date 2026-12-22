/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import TauCeti.Algebra.Module.Submodule.OrbitRelQuotient
public import TauCeti.LinearAlgebra.Quotient.Prod
public import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Quotients of topological modules

A continuous linear equivalence carrying one submodule onto another induces a continuous
linear equivalence of their quotients. This is the topological version of Mathlib's
`Submodule.Quotient.equiv`, and allows quotient fibres to be transported between coordinates.
`Submodule.quotientProdContEquiv` identifies the quotient by a product submodule with
the product of the two quotient topological modules.

The quotient of a topological module by an open submodule is discrete; in particular the quotient
of a discrete topological module by any submodule is discrete, since in a discrete module every
submodule is open. Consequently only finitely many submodules `L ≤ P` contain `U ⊓ P` and lie in a
compact set, for an open submodule `U` (`Submodule.finite_setOf_inf_le_le_subset`): their images
in the discrete quotient by `U` lie in a finite set and determine them.

Mathlib's `QuotientAddGroup.discreteTopology` is the statement for the quotient of a topological
additive group by an *open* subgroup, and supplies the whole proof; because it is a theorem
rather than an instance (Mathlib notes that `IsOpen` would have to be a class for that), instance
search cannot use it, so this file records it for `M ⧸ p` as a theorem, and the discrete case as
an instance. This is the same bridge from `QuotientAddGroup` to `Submodule.Quotient` that
Mathlib's own `Submodule.isTopologicalAddGroup_quotient` and `Submodule.t3_quotient_of_isClosed`
provide.

The quotient by a dense submodule is indiscrete (`Submodule.Quotient.indiscreteTopology_of_dense`),
so the algebraic quotient by a dense proper submodule is a nonzero module whose separation quotient
is trivial.

The orbit space `AddAction.orbitRel.Quotient p M` of translation by a submodule, the standard
carrier for quotients such as complex tori, is second countable when `M` is
(`Submodule.instSecondCountableTopologyOrbitRelQuotient`), by Mathlib's
`ContinuousConstVAdd.secondCountableTopology`. It is a topological additive group when `M` is
(`Submodule.instIsTopologicalAddGroupOrbitRelQuotient`), and it is isomorphic to `M ⧸ p` as a
topological additive group (`Submodule.orbitRelQuotientContinuousAddEquiv`). The map of orbit
spaces induced by a continuous semilinear map is continuous
(`Submodule.continuous_orbitRelQuotientMap`). If a group `Γ` acts on `E / L` so that the orbits
are the classes of the cosets of a submodule `L'`, then the orbit space `(E / L) / Γ` is
homeomorphic to `E / L'` (`Submodule.orbitRelQuotientOrbitRelQuotientHomeomorph`); for instance
the quotient of a torus by translations by a finite subgroup, or by a cyclic group acting by
translations by multiples of a torsion point, is again a torus.
-/

public section

namespace Submodule

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [SeparatelyContinuousAdd M] [AddCommGroup N] [Module R N] [TopologicalSpace N]
  [SeparatelyContinuousAdd N]

/-- The quotient by a product submodule is continuously linearly equivalent to the product
of the two quotients. Only separate continuity of addition is required; the submodules need not
be closed. -/
def quotientProdContEquiv (p : Submodule R M) (q : Submodule R N) :
    ((M × N) ⧸ p.prod q) ≃L[R] (M ⧸ p) × (N ⧸ q) where
  __ := p.quotientProdEquiv q
  continuous_toFun := (p.prod q).isQuotientMap_mkQL.continuous_iff.2
    (((p.mkQL.continuous.comp continuous_fst).prodMk
      (q.mkQL.continuous.comp continuous_snd)).congr fun x ↦
        (quotientProdEquiv_apply_mk p q x).symm)
  continuous_invFun := by
    -- The submodule and additive-group quotient projections are the same map.
    have hp : IsOpenQuotientMap p.mkQL :=
      QuotientAddGroup.isOpenQuotientMap_mk (N := p.toAddSubgroup)
    have hq : IsOpenQuotientMap q.mkQL :=
      QuotientAddGroup.isOpenQuotientMap_mk (N := q.toAddSubgroup)
    exact (hp.prodMap hq).isQuotientMap.continuous_iff.2
      ((p.prod q).mkQL.continuous.congr fun x ↦
        (quotientProdEquiv_symm_apply_mk p q x.1 x.2).symm)

/-- The quotient-product comparison sends the class of a pair to its component classes. -/
@[simp]
theorem quotientProdContEquiv_apply_mk (p : Submodule R M) (q : Submodule R N) (x : M × N) :
    p.quotientProdContEquiv q (Quotient.mk x) = (Quotient.mk x.1, Quotient.mk x.2) :=
  quotientProdEquiv_apply_mk p q x

/-- The inverse quotient-product comparison sends component classes to the class of their pair. -/
@[simp]
theorem quotientProdContEquiv_symm_apply_mk
    (p : Submodule R M) (q : Submodule R N) (x : M) (y : N) :
    (p.quotientProdContEquiv q).symm (Quotient.mk x, Quotient.mk y) = Quotient.mk (x, y) :=
  quotientProdEquiv_symm_apply_mk p q x y

end Submodule

namespace Submodule.Quotient

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [SeparatelyContinuousAdd M]

/-- The quotient of a topological module by an open submodule is discrete. -/
theorem discreteTopology_of_isOpen (p : Submodule R M) (hp : IsOpen (p : Set M)) :
    DiscreteTopology (M ⧸ p) :=
  QuotientAddGroup.discreteTopology (N := p.toAddSubgroup) hp

omit [SeparatelyContinuousAdd M] in
/-- The quotient of a discrete topological module by a submodule is discrete. -/
instance discreteTopology [DiscreteTopology M] (p : Submodule R M) : DiscreteTopology (M ⧸ p) :=
  discreteTopology_of_isOpen p (isOpen_discrete _)

/-- The quotient of a topological module by a dense submodule is indiscrete: a nonempty open
saturated subset of `M` contains a translate of the dense submodule through every point. In
particular such a quotient is nonzero whenever the submodule is proper, while its separation
quotient is trivial. -/
theorem indiscreteTopology_of_dense (p : Submodule R M) (hp : Dense (p : Set M)) :
    IndiscreteTopology (M ⧸ p) := by
  refine ⟨top_unique fun U hU ↦ (TopologicalSpace.isOpen_top_iff U).2 ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · exact .inl rfl
  refine .inr (Set.eq_univ_of_forall fun y ↦ ?_)
  induction y using Submodule.Quotient.induction_on with | _ y
  induction u using Submodule.Quotient.induction_on with | _ u
  have hV : IsOpen ((fun h ↦ p.mkQ (y + h)) ⁻¹' U) :=
    hU.preimage (continuous_quot_mk.comp SeparatelyContinuousAdd.continuous_const_add)
  obtain ⟨h, hhV, hhp⟩ := hp.inter_open_nonempty _ hV ⟨u - y, by simpa using hu⟩
  have hy : p.mkQ (y + h) = Quotient.mk y := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.eq]
    simpa using hhp
  rw [← hy]
  exact hhV

end Submodule.Quotient

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [SeparatelyContinuousAdd M]

/-- **Finitely many submodules are squeezed between an open submodule and a compact set.** For an
open submodule `U`, a submodule `P` and a compact set `C`, only finitely many submodules `L ≤ P`
contain `U ⊓ P` and lie in `C`. Such an `L` is recovered from its image in the discrete quotient
`M ⧸ U` as `(L ⊔ U) ⊓ P`, and that image lies in the finite image of `C`. -/
theorem finite_setOf_inf_le_le_subset {U : Submodule R M} (hU : IsOpen (U : Set M))
    (P : Submodule R M) {C : Set M} (hC : IsCompact C) :
    {L : Submodule R M | U ⊓ P ≤ L ∧ L ≤ P ∧ (L : Set M) ⊆ C}.Finite := by
  have := Quotient.discreteTopology_of_isOpen U hU
  have hfin : (U.mkQ '' C).Finite := (hC.image U.continuous_mkQ).finite_of_discrete
  -- `L` is the preimage of its image, cut down to `P`, by the modular law.
  have hrec {L : Submodule R M} (hUL : U ⊓ P ≤ L) (hLP : L ≤ P) :
      (L.map U.mkQ).comap U.mkQ ⊓ P = L := by
    rw [comap_map_mkQ, sup_comm, sup_inf_assoc_of_le U hLP, sup_eq_left.2 hUL]
  refine Set.Finite.of_injOn (f := fun L : Submodule R M ↦ ((L.map U.mkQ : Submodule R (M ⧸ U)) :
    Set (M ⧸ U))) (fun L hL ↦ (map_coe U.mkQ L).trans_subset (Set.image_mono hL.2.2))
    (fun L hL L' hL' h ↦ ?_) hfin.finite_subsets
  rw [← hrec hL.1 hL.2.1, ← hrec hL'.1 hL'.2.1, SetLike.coe_injective h]

end Submodule

/-- The quotient of a second countable topological module by translations by a submodule is
second countable. -/
instance Submodule.instSecondCountableTopologyOrbitRelQuotient {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [ContinuousAdd M]
    [SecondCountableTopology M] (p : Submodule R M) :
    SecondCountableTopology (AddAction.orbitRel.Quotient p M) :=
  ContinuousConstVAdd.secondCountableTopology

/-- The orbit space of translation by a submodule of a topological additive group, with the group
structure of `M ⧸ p` (`Submodule.instAddCommGroupOrbitRelQuotient`), is a topological additive
group: the orbit projection is an open quotient map, so its square is a quotient map. -/
instance Submodule.instIsTopologicalAddGroupOrbitRelQuotient {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    (p : Submodule R M) : IsTopologicalAddGroup (AddAction.orbitRel.Quotient p M) where
  continuous_add :=
    (AddAction.isOpenQuotientMap_quotientMk.prodMap
        AddAction.isOpenQuotientMap_quotientMk).isQuotientMap.continuous_iff.2 <|
      (continuous_quotient_mk'.comp continuous_add).congr fun x ↦
        (p.orbitRelQuotient_mk_add x.1 x.2).symm
  continuous_neg :=
    AddAction.isOpenQuotientMap_quotientMk.isQuotientMap.continuous_iff.2 <|
      (continuous_quotient_mk'.comp continuous_neg).congr fun x ↦ (p.orbitRelQuotient_mk_neg x).symm

/-- `Submodule.orbitRelQuotientAddEquiv` as an isomorphism of topological additive groups: the
orbit space of translation by `p` and `M ⧸ p` are both quotients of `M` by the same relation. -/
def Submodule.orbitRelQuotientContinuousAddEquiv {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [TopologicalSpace M] (p : Submodule R M) :
    AddAction.orbitRel.Quotient p M ≃ₜ+ M ⧸ p where
  __ := p.orbitRelQuotientAddEquiv
  continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.2 <|
    continuous_quotient_mk'.congr fun x ↦ (p.orbitRelQuotientAddEquiv_mk x).symm
  continuous_invFun := p.isQuotientMap_mkQ.continuous_iff.2 <|
    continuous_quotient_mk'.congr fun x ↦ (p.orbitRelQuotientAddEquiv_symm_mk x).symm

/-- `Submodule.orbitRelQuotientContinuousAddEquiv` sends the orbit of `x` to the class of `x`. -/
@[simp]
theorem Submodule.orbitRelQuotientContinuousAddEquiv_mk {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [TopologicalSpace M] (p : Submodule R M) (x : M) :
    p.orbitRelQuotientContinuousAddEquiv (_root_.Quotient.mk (AddAction.orbitRel p M) x) =
      Submodule.Quotient.mk x :=
  p.orbitRelQuotientAddEquiv_mk x

/-- The inverse of `Submodule.orbitRelQuotientContinuousAddEquiv` sends the class of `x` to the
orbit of `x`. -/
@[simp]
theorem Submodule.orbitRelQuotientContinuousAddEquiv_symm_mk {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] (p : Submodule R M) (x : M) :
    p.orbitRelQuotientContinuousAddEquiv.symm (Submodule.Quotient.mk x) =
      _root_.Quotient.mk (AddAction.orbitRel p M) x :=
  p.orbitRelQuotientAddEquiv_symm_mk x

/-- If a closed submodule `S` contains `p`, its image `S / p` in the orbit space of translation by
`p` is closed. -/
theorem Submodule.isClosed_orbitRelQuotient_mk_image {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [TopologicalSpace M] {p S : Submodule R M} (hpS : p ≤ S)
    (hS : IsClosed (S : Set M)) :
    IsClosed (_root_.Quotient.mk (AddAction.orbitRel p M) '' S) := by
  rw [← isQuotientMap_quotient_mk'.isClosed_preimage]
  convert hS using 1
  refine Set.Subset.antisymm (fun x ⟨y, hy, hyx⟩ ↦ ?_) (Set.subset_preimage_image _ _)
  simpa using S.sub_mem hy (hpS (p.orbitRel_apply_iff_sub_mem.1 (_root_.Quotient.exact hyx)))

/-- The map of orbit spaces induced by a continuous semilinear map `f` carrying `p` into `q` is
continuous. -/
theorem Submodule.continuous_orbitRelQuotientMap {R M R₂ M₂ : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [TopologicalSpace M] [Ring R₂] [AddCommGroup M₂] [Module R₂ M₂]
    [TopologicalSpace M₂] (p : Submodule R M) (q : Submodule R₂ M₂) {τ₁₂ : R →+* R₂}
    {f : M →ₛₗ[τ₁₂] M₂} (h : p ≤ q.comap f) (hf : Continuous f) :
    Continuous (p.orbitRelQuotientMap q f h) :=
  isQuotientMap_quotient_mk'.continuous_iff.2 <|
    (continuous_quotient_mk'.comp hf).congr fun x ↦ (p.orbitRelQuotientMap_mk q f h x).symm

section OrbitRelQuotientOrbitRelQuotient

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
  {L L' : Submodule R E} {Γ : Type*} [Group Γ] [MulAction Γ (AddAction.orbitRel.Quotient L E)]

variable (L L' Γ) in
/-- **The quotient of `E / L` by an action whose orbits are the cosets of `L'` is `E / L'`.** If
two classes `[v]` and `[w]` of `E / L` lie in one orbit of `Γ` exactly when `w - v ∈ L'`, then the
orbit space `(E / L) / Γ` is homeomorphic to `E / L'`, by the map sending the orbit of `[v]` to the
class of `v` modulo `L'`. This is `Topology.IsQuotientMap.orbitRelQuotientHomeomorph` for the
reduction `E / L → E / L'`, a quotient map whose fibres are the orbits of `Γ`. -/
noncomputable def Submodule.orbitRelQuotientOrbitRelQuotientHomeomorph
    (h : ∀ v w : E, (_root_.Quotient.mk _ w : AddAction.orbitRel.Quotient L E) ∈
      MulAction.orbit Γ (_root_.Quotient.mk _ v) ↔ w - v ∈ L') :
    MulAction.orbitRel.Quotient Γ (AddAction.orbitRel.Quotient L E) ≃ₜ
      AddAction.orbitRel.Quotient L' E :=
  (Topology.IsQuotientMap.of_comp (f := _root_.Quotient.mk (AddAction.orbitRel L E))
    continuous_quotient_mk'
    (L.continuous_orbitRelQuotientMap L' (f := LinearMap.id)
      (L.le_of_mem_orbit_orbitRelQuotient_mk_iff h) continuous_id)
    (by
      simp only [Function.comp_def, orbitRelQuotientMap_mk, LinearMap.id_apply]
      exact isQuotientMap_quotient_mk')).orbitRelQuotientHomeomorph
    fun x y ↦ by
      induction x, y using _root_.Quotient.inductionOn₂ with | h w v =>
      rw [orbitRelQuotientMap_mk, orbitRelQuotientMap_mk, LinearMap.id_apply, LinearMap.id_apply,
        orbitRelQuotient_mk_eq_mk_iff, h v w]

variable (h : ∀ v w : E, (_root_.Quotient.mk _ w : AddAction.orbitRel.Quotient L E) ∈
  MulAction.orbit Γ (_root_.Quotient.mk _ v) ↔ w - v ∈ L')

/-- The homeomorphism `(E / L) / Γ ≃ₜ E / L'` sends the orbit of the class of `v` to the class of
`v`. -/
@[simp]
theorem Submodule.orbitRelQuotientOrbitRelQuotientHomeomorph_mk (v : E) :
    orbitRelQuotientOrbitRelQuotientHomeomorph L L' Γ h
        (_root_.Quotient.mk _ (_root_.Quotient.mk _ v)) =
      _root_.Quotient.mk _ v := by
  rw [orbitRelQuotientOrbitRelQuotientHomeomorph,
    Topology.IsQuotientMap.orbitRelQuotientHomeomorph_mk, orbitRelQuotientMap_mk,
    LinearMap.id_apply]

/-- The inverse of the homeomorphism `(E / L) / Γ ≃ₜ E / L'` sends the class of `v` to the orbit
of the class of `v`. -/
@[simp]
theorem Submodule.orbitRelQuotientOrbitRelQuotientHomeomorph_symm_mk (v : E) :
    (orbitRelQuotientOrbitRelQuotientHomeomorph L L' Γ h).symm (_root_.Quotient.mk _ v) =
      _root_.Quotient.mk _ (_root_.Quotient.mk _ v) :=
  (Homeomorph.symm_apply_eq _).2 (orbitRelQuotientOrbitRelQuotientHomeomorph_mk h v).symm

end OrbitRelQuotientOrbitRelQuotient

namespace ContinuousLinearEquiv

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [AddCommGroup N] [Module R N] [TopologicalSpace N]

/-- A continuous linear equivalence carrying `P` onto `Q` induces a continuous linear
equivalence of the quotient topological modules. -/
def quotientEquiv (e : M ≃L[R] N) (P : Submodule R M) (Q : Submodule R N)
    (h : P.map e.toLinearMap = Q) : (M ⧸ P) ≃L[R] (N ⧸ Q) where
  __ := Submodule.Quotient.equiv P Q e.toLinearEquiv h
  continuous_toFun := P.isQuotientMap_mkQL.continuous_iff.mpr (by
    convert Q.mkQL.continuous.comp e.continuous using 1
    funext x
    simp)
  continuous_invFun := Q.isQuotientMap_mkQL.continuous_iff.mpr (by
    convert P.mkQL.continuous.comp e.symm.continuous using 1
    funext x
    simp)

/-- The induced quotient equivalence sends the class of `x` to the class of `e x`. -/
@[simp]
theorem quotientEquiv_mk (e : M ≃L[R] N) (P : Submodule R M) (Q : Submodule R N)
    (h : P.map e.toLinearMap = Q) (x : M) :
    e.quotientEquiv P Q h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (e x) := by
  simp [quotientEquiv]

/-- Inverting the induced quotient equivalence induces the inverse ambient equivalence. -/
@[simp]
theorem quotientEquiv_symm (e : M ≃L[R] N) (P : Submodule R M) (Q : Submodule R N)
    (h : P.map e.toLinearMap = Q) :
    (e.quotientEquiv P Q h).symm =
      e.symm.quotientEquiv Q P ((Submodule.map_symm_eq_iff e.toLinearEquiv).mpr h) := by
  ext x
  rfl

/-- The quotient equivalence induced by the identity is the identity. -/
@[simp]
theorem quotientEquiv_refl (P : Submodule R M) :
    (ContinuousLinearEquiv.refl R M).quotientEquiv P P (Submodule.map_id P) =
      ContinuousLinearEquiv.refl R (M ⧸ P) := by
  ext z
  obtain ⟨x, rfl⟩ := P.mkQ_surjective z
  exact quotientEquiv_mk (ContinuousLinearEquiv.refl R M) P P (Submodule.map_id P) x

/-- Inducing quotient equivalences commutes with composition. -/
theorem quotientEquiv_trans {O : Type*} [AddCommGroup O] [Module R O] [TopologicalSpace O]
    (e : M ≃L[R] N) (e' : N ≃L[R] O)
    (P : Submodule R M) (Q : Submodule R N) (S : Submodule R O)
    (he : P.map e.toLinearMap = Q) (he' : Q.map e'.toLinearMap = S) :
    (e.trans e').quotientEquiv P S (by
      -- Mathlib has no `trans_toLinearMap` lemma; this exposes the composite linear map
      -- underlying `trans` so `Submodule.map_comp` can rewrite the submodule image.
      change P.map (e'.toLinearMap.comp e.toLinearMap) = S
      rw [Submodule.map_comp, he, he']) =
      (e.quotientEquiv P Q he).trans (e'.quotientEquiv Q S he') := by
  ext z
  obtain ⟨x, rfl⟩ := P.mkQ_surjective z
  simp only [ContinuousLinearEquiv.trans_apply, Submodule.mkQ_apply, quotientEquiv_mk]

end ContinuousLinearEquiv
