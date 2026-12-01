/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.Topology.VectorBundle.Thom.Attachment.Single
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.AlgebraicTopology.Cohomology.Triple
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# Attaching finite families of disc bundles and Thom-pair decompositions

Let `Eᵢ → Bᵢ` (`i : ι`, `[Finite ι]`) be a finite family of real vector bundles equipped with fibre
gauges `ρᵢ : TotalSpace (F i) (E i) → ℝ` (`TauCeti.IsFiberGauge`), with disc bundles
`D_{ρᵢ}(Eᵢ) = {ρᵢ ≤ 1}` and sphere bundles `S_{ρᵢ}(Eᵢ) = {ρᵢ = 1}` (`TauCeti.gaugeDiscBundle`,
`TauCeti.gaugeSphereBundle`). This covers unit fibre norms (`TauCeti.isFiberGauge_norm`),
rescalings by continuous positive radius functions `rᵢ : Bᵢ → ℝ`
(`TauCeti.IsFiberGauge.div_comp_proj`), and quadratic-form / Morse–Bott normal Hessian gauges
(`TauCeti.isFiberGauge_sqrt`).

Suppose `Z` is obtained from a closed subset `X` by attaching `D_{ρᵢ}(Eᵢ)` along `S_{ρᵢ}(Eᵢ)`
through closed embeddings `fᵢ : (D_{ρᵢ}(Eᵢ), S_{ρᵢ}(Eᵢ)) ⟶ (Z, X)` whose open disc interiors
`fᵢ(D_{ρᵢ}(Eᵢ)) \ X` are pairwise disjoint (while their attaching sphere images inside `X` may
overlap arbitrarily). This file proves that the maps `fᵢ` induce direct-sum decompositions on
relative singular homology and cohomology in every degree, and identifies each summand with the
Thom pair `(Eᵢ, (Eᵢ)₀)`:

* **Direct-sum isomorphism on relative singular homology**
  (`TauCeti.isIso_biproductDesc_singularHomologyMap_of_attach_gaugeDiscBundles`,
  `TauCeti.singularHomologyIsoThomPairsOfAttachGaugeDiscBundles`):
  `⨁ᵢ Hₙ(Eᵢ, (Eᵢ)₀; R) ≅ Hₙ(Z, X; R)`.
* **Direct-sum isomorphism on relative singular cohomology**
  (`TauCeti.isIso_biproductLift_singularCohomologyMap_of_attach_gaugeDiscBundles`,
  `TauCeti.singularCohomologyIsoThomPairsOfAttachGaugeDiscBundles`):
  `Hⁿ(Z, X; R, M) ≅ ⨁ᵢ Hⁿ(Eᵢ, (Eᵢ)₀; R, M)`.
* **Ambient strong deformation retract**
  (`TauCeti.singularHomologyIsoThomPairsOfDeformationRetractAttachGaugeDiscBundles`): when `Y`
  contains `Z` and strong deformation retracts onto `Z`, `⨁ᵢ Hₙ(Eᵢ, (Eᵢ)₀; R) ≅ Hₙ(Y, X; R)`, and
  the attaching maps followed by the inclusion into `(Y, X)` induce isomorphisms
  `⨁ᵢ Hₙ(D_{ρᵢ}(Eᵢ), S_{ρᵢ}(Eᵢ); R) ≅ Hₙ(Y, X; R)` and
  `Hⁿ(Y, X; R, M) ≅ ⨁ᵢ Hⁿ(D_{ρᵢ}(Eᵢ), S_{ρᵢ}(Eᵢ); R, M)`
  (`TauCeti.isIso_biproductDesc_singularHomologyMap_of_homotopyRel_attach_gaugeDiscBundles`,
  `TauCeti.isIso_biproductLift_singularCohomologyMap_of_homotopyRel_attach_gaugeDiscBundles`).
  The same holds when the disc bundles are given by maps `gᵢ` into an ambient space whose
  restrictions to the disc bundles are closed embeddings
  (`TauCeti.exists_isIso_of_homotopyRel_attach_gaugeDiscBundles`).
* **A single attached disc bundle**
  (`TauCeti.exists_isIso_of_homotopyRel_attach_discBundle`,
  `TauCeti.exists_isIso_singularHomologyMap_of_homotopyRel_attach_discBundle`,
  `TauCeti.exists_isIso_singularCohomologyMap_of_homotopyRel_attach_discBundle`): if a space `T`
  strong deformation retracts onto a closed subset `A` with a disc bundle attached along `S_ρ(E)`
  by a closed embedding of `D_ρ(E)` into `T`, then the relative homology and cohomology of `(T, A)`
  are those of `(D_ρ(E), S_ρ(E))`. This is the case of a family indexed by `Unit`.

For a family indexed by `Option α`, let `X'` be the union of `X` with the images of `f (some j)`.
Because each `f (some j)` is a closed embedding and `α` is finite, `X'` is closed in `Z`, and the
remaining bundle `f none` meets `X'` only along its sphere bundle. In the long exact sequence of the
triple `(Z, X', X)`, the map from `(D_{ρ_none}(E_none), S_{ρ_none}(E_none))` into `(Z, X)` lifts
the isomorphism onto `(Z, X')` in every degree, splitting the triple sequence in both homology
(`TauCeti.TopTriple.isIso_biprod_desc_singularHomology`) and cohomology
(`TauCeti.TopTriple.isIso_biprod_lift_singularCohomology`).

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press (1963),
  §3 and §5.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §2.1 and §4.D.
-/

noncomputable section

open Bundle CategoryTheory Limits Set Topology

universe uF w v u

namespace TauCeti

/-! ### Attaching a finite family of gauge disc bundles -/

section FiniteFamily

private structure GaugeAttachData.{uι, uF', w'} (ι : Type uι) where
  {Z : Type w'}
  [tZ : TopologicalSpace Z]
  X : Set Z
  {B : ι → Type w'}
  {F : ι → Type uF'}
  {E : ∀ i, B i → Type w'}
  [tB : ∀ i, TopologicalSpace (B i)]
  [nF : ∀ i, NormedAddCommGroup (F i)]
  [sF : ∀ i, NormedSpace ℝ (F i)]
  [gE : ∀ i b, AddCommGroup (E i b)]
  [mE : ∀ i b, Module ℝ (E i b)]
  [tEf : ∀ i b, TopologicalSpace (E i b)]
  [tE : ∀ i, TopologicalSpace (TotalSpace (F i) (E i))]
  [fb : ∀ i, FiberBundle (F i) (E i)]
  [vb : ∀ i, VectorBundle ℝ (F i) (E i)]
  ρ : ∀ i, TotalSpace (F i) (E i) → ℝ
  hρ : ∀ i, IsFiberGauge (ρ i)
  f : ∀ i, gaugeDiscSpherePair (ρ i) ⟶ TopPair.ofSubset (X := TopCat.of Z) X
  hf : ∀ i, IsClosedEmbedding (TopPair.Hom.fst (f i))
  hX : IsClosed X
  hfX : ∀ i (v : gaugeDiscBundle (ρ i)),
    TopPair.Hom.fst (f i) v ∈ X → (v : TotalSpace (F i) (E i)) ∈ gaugeSphereBundle (ρ i)
  hdisj : Pairwise fun i j ↦
    Disjoint (range (TopPair.Hom.fst (f i)) \ X) (range (TopPair.Hom.fst (f j)) \ X)
  hfcover : X ∪ ⋃ i, range (TopPair.Hom.fst (f i)) = univ

attribute [local instance] GaugeAttachData.tZ GaugeAttachData.tB GaugeAttachData.nF
  GaugeAttachData.sF GaugeAttachData.gE GaugeAttachData.mE GaugeAttachData.tEf
  GaugeAttachData.tE GaugeAttachData.fb GaugeAttachData.vb

private abbrev GaugeAttachData.reindex {α β : Type*} (D : GaugeAttachData.{_, uF, w} β)
    (e : α ≃ β) : GaugeAttachData.{_, uF, w} α :=
  ⟨D.X, fun i ↦ D.ρ (e i), fun i ↦ D.hρ (e i), fun i ↦ D.f (e i), fun i ↦ D.hf (e i), D.hX,
    fun i ↦ D.hfX (e i), fun _ _ hne ↦ D.hdisj (e.injective.ne hne),
    eq_univ_of_forall fun z ↦ (eq_univ_iff_forall.1 D.hfcover z).imp_right fun hz ↦ by
      obtain ⟨b, hb⟩ := mem_iUnion.1 hz
      obtain ⟨a, rfl⟩ := e.surjective b
      exact mem_iUnion.2 ⟨a, hb⟩⟩

section OptionStep

variable {α : Type*} (D : GaugeAttachData.{_, uF, w} (Option α))

private def intermediateSubset : Set D.Z :=
  D.X ∪ ⋃ j : α, range (TopPair.Hom.fst (D.f (some j)))

private lemma subset_intermediateSubset : D.X ⊆ intermediateSubset D := subset_union_left

private lemma isClosed_intermediateSubset [Finite α] : IsClosed (intermediateSubset D) :=
  D.hX.union (isClosed_iUnion_of_finite fun j ↦ (D.hf (some j)).isClosed_range)

private def restrictAttachSome (j : α) :
    gaugeDiscSpherePair (D.ρ (some j)) ⟶
      TopPair.ofSubset (X := TopCat.of (intermediateSubset D)) (Subtype.val ⁻¹' D.X) :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun v ↦ ⟨TopPair.Hom.fst (D.f (some j)) v, Or.inr (mem_iUnion.2 ⟨j, v, rfl⟩)⟩,
      Continuous.subtype_mk (TopPair.Hom.fst (D.f (some j))).hom.continuous _⟩)
    (TopCat.ofHom ⟨fun v ↦ ⟨⟨(TopPair.Hom.snd (D.f (some j)) v).val,
        Or.inl (TopPair.Hom.snd (D.f (some j)) v).property⟩,
        (TopPair.Hom.snd (D.f (some j)) v).property⟩,
      Continuous.subtype_mk (Continuous.subtype_mk
        (continuous_subtypeVal.comp (TopPair.Hom.snd (D.f (some j))).hom.continuous) _) _⟩)
    (TopCat.ext fun v ↦ Subtype.ext (TopPair.Hom.w_apply (D.f (some j)) v))

private abbrev restrictSomeData [Finite α] : GaugeAttachData.{_, uF, w} α :=
  ⟨Subtype.val ⁻¹' D.X, fun j ↦ D.ρ (some j), fun j ↦ D.hρ (some j), restrictAttachSome D,
    fun j ↦ ((isClosed_intermediateSubset D).isClosedEmbedding_subtypeVal.of_comp_iff
      (f := TopPair.Hom.fst (restrictAttachSome D j))).1 (D.hf (some j)),
    D.hX.preimage continuous_subtypeVal, fun j v hv ↦ D.hfX (some j) v hv,
    fun _ _ hj ↦ disjoint_left.2 fun ⟨_, _⟩ ⟨⟨v, hv⟩, hzX⟩ ⟨⟨w, hw⟩, _⟩ ↦
      disjoint_left.1 (D.hdisj ((Option.some_injective α).ne hj))
        ⟨⟨v, congrArg Subtype.val hv⟩, hzX⟩ ⟨⟨w, congrArg Subtype.val hw⟩, hzX⟩,
    eq_univ_of_forall fun ⟨_, hz⟩ ↦ hz.elim Or.inl fun hzU ↦ by
      obtain ⟨j, v, rfl⟩ := mem_iUnion.1 hzU
      exact Or.inr (mem_iUnion.2 ⟨j, v, rfl⟩)⟩

private abbrev innerPairIso :
    TopPair.ofSubset (X := TopCat.of (intermediateSubset D)) (Subtype.val ⁻¹' D.X) ≅
      TopTriple.innerPair.obj
        (TopTriple.ofSubset (X := TopCat.of D.Z) (subset_intermediateSubset D)) :=
  TopPair.ofSubsetPreimageValIso (X := TopCat.of D.Z) (subset_intermediateSubset D)

private lemma restrictAttachSome_comp_innerToTotal (j : α) :
    restrictAttachSome D j ≫ (innerPairIso D).hom ≫
        TopTriple.innerToTotal.app
          (TopTriple.ofSubset (X := TopCat.of D.Z) (subset_intermediateSubset D)) =
      (D.f (some j) : _ ⟶ TopTriple.totalPair.obj
        (TopTriple.ofSubset (X := TopCat.of D.Z) (subset_intermediateSubset D))) :=
  TopPair.hom_ext_of_fst _ <| TopCat.ext fun v ↦
    (ConcreteCategory.comp_apply _ _ v).trans <| (ConcreteCategory.comp_apply _ _ _).trans <|
      (congrArg (TopPair.Hom.fst (TopTriple.innerToTotal.app _))
        (TopPair.ofSubsetPreimageValIso_hom_fst_apply _)).trans rfl

private lemma mem_gaugeSphereBundle_attachNone (v : gaugeDiscBundle (D.ρ none))
    (hv : TopPair.Hom.fst ((D.f none : _ ⟶ TopTriple.totalPair.obj
        (TopTriple.ofSubset (X := TopCat.of D.Z) (subset_intermediateSubset D))) ≫
      TopTriple.totalToOuter.app
        (TopTriple.ofSubset (X := TopCat.of D.Z) (subset_intermediateSubset D))) v ∈
          intermediateSubset D) :
    (v : TotalSpace (D.F none) (D.E none)) ∈ gaugeSphereBundle (D.ρ none) := by
  rcases (hv : TopPair.Hom.fst (D.f none) v ∈ intermediateSubset D) with hvX | hvU
  · exact D.hfX none v hvX
  · obtain ⟨j, w, hw⟩ := mem_iUnion.1 hvU
    exact D.hfX none v (by_contra fun hnX ↦
      disjoint_left.1 (D.hdisj (Option.some_ne_none j).symm) ⟨⟨v, rfl⟩, hnX⟩ ⟨⟨w, hw⟩, hnX⟩)

private lemma cover_attachNone :
    intermediateSubset D ∪
      range (TopPair.Hom.fst ((D.f none : _ ⟶ TopTriple.totalPair.obj
          (TopTriple.ofSubset (X := TopCat.of D.Z) (subset_intermediateSubset D))) ≫
        TopTriple.totalToOuter.app
          (TopTriple.ofSubset (X := TopCat.of D.Z) (subset_intermediateSubset D)))) = univ :=
  eq_univ_of_forall fun z ↦ (eq_univ_iff_forall.1 D.hfcover z).elim (Or.inl ∘ Or.inl) fun hzU ↦ by
    obtain ⟨i | j, v, rfl⟩ := mem_iUnion.1 hzU
    · exact Or.inr ⟨v, rfl⟩
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨j, v, rfl⟩))

private theorem isIso_biproductDesc_option [Finite α]
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] [HasFiniteBiproducts C]
    (R : C) (n : ℕ)
    (hsome0 : IsIso (biproduct.desc fun j ↦
      TopPair.singularHomologyMap ((restrictSomeData D).f j) R n)) :
    IsIso (biproduct.desc fun i ↦ TopPair.singularHomologyMap (D.f i) R n) := by
  let T := TopTriple.ofSubset (X := TopCat.of D.Z) (subset_intermediateSubset D)
  let f' : ∀ i, gaugeDiscSpherePair (D.ρ i) ⟶ TopTriple.totalPair.obj T := D.f
  have hnone : ∀ m, IsIso (TopPair.singularHomologyMap (f' none) R m ≫
      TopPair.singularHomologyMap (TopTriple.totalToOuter.app T) R m) := fun m ↦ by
    rw [← TopPair.singularHomologyMap_comp (f' none) R (TopTriple.totalToOuter.app T) m]
    exact isIso_singularHomologyMap_of_attach_gaugeDiscBundle (D.hρ none)
      (isClosed_intermediateSubset D) R m (D.hf none)
      (mem_gaugeSphereBundle_attachNone D) (cover_attachNone D)
  have hsplit := T.isIso_biprod_desc_singularHomology R n
    (TopPair.singularHomologyMap (f' none) R n)
    (TopPair.singularHomologyMap (f' none) R (n + 1)) (hnone n) (hnone (n + 1))
  let hsomeIso :=
    asIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap ((restrictSomeData D).f j) R n) ≪≫
      TopPair.singularHomologyMapIso R (innerPairIso D) n
  have hfac := biproductOptionIso_hom_comp_biprod_desc
    (f := fun i ↦ (gaugeDiscSpherePair (D.ρ i)).singularHomology R n) hsomeIso
    (TopPair.singularHomologyMap (f' none) R n)
    (TopPair.singularHomologyMap (TopTriple.innerToTotal.app T) R n)
    (fun i ↦ TopPair.singularHomologyMap (f' i) R n) rfl fun j ↦ by
      rw [Iso.trans_hom, asIso_hom, TopPair.singularHomologyMapIso_hom, Category.assoc,
        biproduct.ι_desc_assoc, ← TopPair.singularHomologyMap_comp,
        ← TopPair.singularHomologyMap_comp, restrictAttachSome_comp_innerToTotal]
  have hiso : IsIso (biproduct.desc fun i ↦ TopPair.singularHomologyMap (f' i) R n) := by
    rw [← hfac]; infer_instance
  exact hiso

private theorem isIso_biproductLift_option [Finite α]
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
    (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ)
    (hsome0 : IsIso (biproduct.lift fun j ↦
      TopPair.singularCohomologyMap (R := R) (k := k) (M := M) ((restrictSomeData D).f j) n)) :
    IsIso (biproduct.lift fun i ↦
      TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (D.f i) n) := by
  let T := TopTriple.ofSubset (X := TopCat.of D.Z) (subset_intermediateSubset D)
  let f' : ∀ i, gaugeDiscSpherePair (D.ρ i) ⟶ TopTriple.totalPair.obj T := D.f
  have hnone : ∀ m, IsIso
      (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
          (TopTriple.totalToOuter.app T) m ≫
        TopPair.singularCohomologyMap (f' none) m) := fun m ↦ by
    rw [← TopPair.singularCohomologyMap_comp (R := R) (k := k) (M := M)
      (f' none) (TopTriple.totalToOuter.app T) m]
    exact isIso_singularCohomologyMap_of_attach_gaugeDiscBundle (D.hρ none)
      (isClosed_intermediateSubset D) R m k M (D.hf none)
      (mem_gaugeSphereBundle_attachNone D) (cover_attachNone D)
  have hsplit := T.isIso_biprod_lift_singularCohomology R k M n
    (TopPair.singularCohomologyMap (f' none) n)
    (TopPair.singularCohomologyMap (f' none) (n + 1)) (hnone n) (hnone (n + 1))
  let eInner : (TopTriple.innerPair.obj T).singularCohomology R k M n ≅
      (TopPair.ofSubset (X := TopCat.of (intermediateSubset D))
        (Subtype.val ⁻¹' D.X)).singularCohomology R k M n :=
    (TopPair.singularCohomologyFunctor R k M n).mapIso (innerPairIso D).op
  have heInner : eInner.hom =
      TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (innerPairIso D).hom n := rfl
  let hsomeIso :=
    eInner ≪≫
      asIso (biproduct.lift fun j ↦
        TopPair.singularCohomologyMap (R := R) (k := k) (M := M) ((restrictSomeData D).f j) n)
  have hfac := biprod_lift_comp_biproductOptionIso_inv
    (f := fun i ↦ (gaugeDiscSpherePair (D.ρ i)).singularCohomology R k M n) hsomeIso
    (TopPair.singularCohomologyMap (f' none) n)
    (TopPair.singularCohomologyMap (TopTriple.innerToTotal.app T) n)
    (fun i ↦ TopPair.singularCohomologyMap (f' i) n) rfl fun j ↦ by
      rw [Iso.trans_hom, heInner, asIso_hom, Category.assoc, biproduct.lift_π,
        ← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp,
        Category.assoc, restrictAttachSome_comp_innerToTotal]
  have hiso : IsIso (biproduct.lift fun i ↦
      TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (f' i) n) := by
    rw [← hfac]; infer_instance
  exact hiso

end OptionStep

private theorem isIso_biproductDesc_fin
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] [HasFiniteBiproducts C]
    (R : C) (n : ℕ) :
    ∀ (m : ℕ) (D : GaugeAttachData.{_, uF, w} (Fin m)),
      IsIso (biproduct.desc fun i ↦ TopPair.singularHomologyMap (D.f i) R n)
  | 0, D => by
    have hXuniv : D.X = univ := by simpa using D.hfcover
    have htgt := TopPair.isZero_singularHomology_of_surjective_map
      (TopPair.ofSubset (X := TopCat.of D.Z) D.X) R (fun z ↦ ⟨⟨z, hXuniv.symm ▸ mem_univ z⟩, rfl⟩) n
    exact isIso_of_source_target_iso_zero _ (isZero_biproduct_of_isEmpty _).isoZero htgt.isoZero
  | m + 1, D =>
    let e := (finSuccEquiv m).symm
    (isIso_biproductDesc_iff_of_equiv e).1 <|
      isIso_biproductDesc_option (D.reindex e) R n
        (isIso_biproductDesc_fin R n m (restrictSomeData (D.reindex e)))

private theorem isIso_biproductLift_fin
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
    (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ) :
    ∀ (m : ℕ) (D : GaugeAttachData.{_, uF, w} (Fin m)),
      IsIso (biproduct.lift fun i ↦
        TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (D.f i) n)
  | 0, D => by
    have hXuniv : D.X = univ := by simpa using D.hfcover
    have hsrc := TopPair.isZero_singularCohomology_of_surjective_map
      (TopPair.ofSubset (X := TopCat.of D.Z) D.X) R k M
      (fun z ↦ ⟨⟨z, hXuniv.symm ▸ mem_univ z⟩, rfl⟩) n
    exact isIso_of_source_target_iso_zero _ hsrc.isoZero (isZero_biproduct_of_isEmpty _).isoZero
  | m + 1, D =>
    let e := (finSuccEquiv m).symm
    (isIso_biproductLift_iff_of_equiv e).1 <|
      isIso_biproductLift_option (D.reindex e) R k M n
        (isIso_biproductLift_fin R k M n m (restrictSomeData (D.reindex e)))

end FiniteFamily

/-! ### Finite-family Thom-pair decompositions -/

public section

section FamilyDecompositions

variable {ι : Type*} [Finite ι]
  {B : ι → Type w} {F : ι → Type uF} {E : ∀ i, B i → Type w}
  [∀ i, TopologicalSpace (B i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i b, AddCommGroup (E i b)] [∀ i b, Module ℝ (E i b)]
  [∀ i b, TopologicalSpace (E i b)] [∀ i, TopologicalSpace (TotalSpace (F i) (E i))]
  [∀ i, FiberBundle (F i) (E i)] [∀ i, VectorBundle ℝ (F i) (E i)]
  {ρ : ∀ i, TotalSpace (F i) (E i) → ℝ} (hρ : ∀ i, IsFiberGauge (ρ i))

section Subset

variable {Z : Type w} [TopologicalSpace Z] {X : Set Z}
  {f : ∀ i, gaugeDiscSpherePair (ρ i) ⟶ TopPair.ofSubset (X := TopCat.of Z) X}
  (hf : ∀ i, IsClosedEmbedding (TopPair.Hom.fst (f i))) (hX : IsClosed X)
  (hfX : ∀ i (v : gaugeDiscBundle (ρ i)),
    TopPair.Hom.fst (f i) v ∈ X → (v : TotalSpace (F i) (E i)) ∈ gaugeSphereBundle (ρ i))
  (hdisj : Pairwise fun i j ↦
    Disjoint (range (TopPair.Hom.fst (f i)) \ X) (range (TopPair.Hom.fst (f j)) \ X))
  (hfcover : X ∪ ⋃ i, range (TopPair.Hom.fst (f i)) = univ)
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]

include hρ hf hX hfX hdisj hfcover in
/-- **Attaching a finite family of gauge disc bundles induces direct-sum isomorphisms on relative
singular homology.** Let `Eᵢ → Bᵢ` (`i : ι`, `[Finite ι]`) be real vector bundles equipped with
fibre gauges `ρᵢ`, `X` a closed subset of `Z`, and `fᵢ : (D_{ρᵢ}(Eᵢ), S_{ρᵢ}(Eᵢ)) ⟶ (Z, X)` closed
embeddings whose images meet `X` only along `S_{ρᵢ}(Eᵢ)`, whose open disc interiors
`fᵢ(D_{ρᵢ}(Eᵢ)) \ X` are pairwise disjoint, and which together with `X` cover `Z`. Then
`⨁ᵢ Hₙ(D_{ρᵢ}(Eᵢ), S_{ρᵢ}(Eᵢ); R) ⟶ Hₙ(Z, X; R)` is an isomorphism in every degree. -/
theorem isIso_biproductDesc_singularHomologyMap_of_attach_gaugeDiscBundles
    [HasFiniteBiproducts C] (R : C) (n : ℕ) :
    IsIso (biproduct.desc fun i ↦ TopPair.singularHomologyMap (f i) R n) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let D : GaugeAttachData.{_, uF, w} ι := ⟨X, ρ, hρ, f, hf, hX, hfX, hdisj, hfcover⟩
  exact (isIso_biproductDesc_iff_of_equiv e.symm).1
    (isIso_biproductDesc_fin R n m (D.reindex e.symm))

include hρ hf hX hfX hdisj hfcover in
/-- **Attaching a finite family of gauge disc bundles induces direct-sum isomorphisms on relative
singular cohomology.** Under the hypotheses of
`TauCeti.isIso_biproductDesc_singularHomologyMap_of_attach_gaugeDiscBundles`,
`Hⁿ(Z, X; R, M) ⟶ ⨁ᵢ Hⁿ(D_{ρᵢ}(Eᵢ), S_{ρᵢ}(Eᵢ); R, M)` is an isomorphism in every degree. -/
theorem isIso_biproductLift_singularCohomologyMap_of_attach_gaugeDiscBundles
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ) :
    IsIso (biproduct.lift fun i ↦
      TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (f i) n) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let D : GaugeAttachData.{_, uF, w} ι := ⟨X, ρ, hρ, f, hf, hX, hfX, hdisj, hfcover⟩
  exact (isIso_biproductLift_iff_of_equiv e.symm).1
    (isIso_biproductLift_fin R k M n m (D.reindex e.symm))

/-- **Thom-pair homology decomposition of a finite gauge disc-bundle attachment**:
`⨁ᵢ Hₙ(Eᵢ, (Eᵢ)₀; R) ≅ Hₙ(Z, X; R)`. -/
def singularHomologyIsoThomPairsOfAttachGaugeDiscBundles [HasFiniteBiproducts C] (R : C) (n : ℕ) :
    (⨁ fun i ↦ (thomPair (F i) (E i)).singularHomology R n) ≅
      (TopPair.ofSubset (X := TopCat.of Z) X).singularHomology R n :=
  (biproduct.mapIso fun i ↦ (@asIso _ _ _ _
      (TopPair.singularHomologyMap (gaugeDiscSpherePairMap (hρ i)) R n)
      (isIso_singularHomologyMap_gaugeDiscSpherePairMap (hρ i) R n)).symm) ≪≫
  @asIso _ _ _ _ (biproduct.desc fun i ↦ TopPair.singularHomologyMap (f i) R n)
    (isIso_biproductDesc_singularHomologyMap_of_attach_gaugeDiscBundles
      hρ hf hX hfX hdisj hfcover R n)

@[reassoc (attr := simp)]
theorem singularHomologyMap_gaugeDiscSpherePairMap_comp_ι_isoThomPairs_hom
    [HasFiniteBiproducts C] (R : C) (n : ℕ) (i : ι) :
    TopPair.singularHomologyMap (gaugeDiscSpherePairMap (hρ i)) R n ≫
        biproduct.ι (fun j ↦ (thomPair (F j) (E j)).singularHomology R n) i ≫
          (singularHomologyIsoThomPairsOfAttachGaugeDiscBundles
            hρ hf hX hfX hdisj hfcover R n).hom =
      TopPair.singularHomologyMap (f i) R n := by
  have := isIso_singularHomologyMap_gaugeDiscSpherePairMap (hρ i) R n
  have := isIso_biproductDesc_singularHomologyMap_of_attach_gaugeDiscBundles
    hρ hf hX hfX hdisj hfcover R n
  simp [singularHomologyIsoThomPairsOfAttachGaugeDiscBundles]

/-- **Thom-pair cohomology decomposition of a finite gauge disc-bundle attachment**:
`Hⁿ(Z, X; R, M) ≅ ⨁ᵢ Hⁿ(Eᵢ, (Eᵢ)₀; R, M)`. -/
def singularCohomologyIsoThomPairsOfAttachGaugeDiscBundles
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ) :
    (TopPair.ofSubset (X := TopCat.of Z) X).singularCohomology R k M n ≅
      ⨁ fun i ↦ (thomPair (F i) (E i)).singularCohomology R k M n :=
  @asIso _ _ _ _ (biproduct.lift fun i ↦
      TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (f i) n)
    (isIso_biproductLift_singularCohomologyMap_of_attach_gaugeDiscBundles
      hρ hf hX hfX hdisj hfcover R k M n) ≪≫
  biproduct.mapIso fun i ↦ (@asIso _ _ _ _
      (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
        (gaugeDiscSpherePairMap (hρ i)) n)
      (isIso_singularCohomologyMap_gaugeDiscSpherePairMap (hρ i) R k M n)).symm

@[reassoc (attr := simp)]
theorem singularCohomologyIsoThomPairsOfAttachGaugeDiscBundles_hom_comp_π_comp
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ) (i : ι) :
    (singularCohomologyIsoThomPairsOfAttachGaugeDiscBundles
        hρ hf hX hfX hdisj hfcover R k M n).hom ≫
      biproduct.π (fun j ↦ (thomPair (F j) (E j)).singularCohomology R k M n) i ≫
      TopPair.singularCohomologyMap (gaugeDiscSpherePairMap (hρ i)) n =
      TopPair.singularCohomologyMap (f i) n := by
  have := isIso_singularCohomologyMap_gaugeDiscSpherePairMap (hρ i) R k M n
  have := isIso_biproductLift_singularCohomologyMap_of_attach_gaugeDiscBundles
    hρ hf hX hfX hdisj hfcover R k M n
  simp [singularCohomologyIsoThomPairsOfAttachGaugeDiscBundles]

end Subset

section DeformationRetract

variable {M : Type w} [TopologicalSpace M] {X Z Y : Set M} (hXZ : X ⊆ Z) (hZY : Z ⊆ Y)
  {f : ∀ i, gaugeDiscSpherePair (ρ i) ⟶ TopPair.ofInclusion (X := TopCat.of M) hXZ}
  (hf : ∀ i, IsClosedEmbedding (TopPair.Hom.fst (f i)))
  (hX : IsClosed (Subtype.val ⁻¹' X : Set Z))
  (hfX : ∀ i (v : gaugeDiscBundle (ρ i)),
    TopPair.Hom.fst (f i) v ∈ (Subtype.val ⁻¹' X : Set Z) →
      (v : TotalSpace (F i) (E i)) ∈ gaugeSphereBundle (ρ i))
  (hdisj : Pairwise fun i j ↦
    Disjoint (range (TopPair.Hom.fst (f i)) \ Subtype.val ⁻¹' X)
      (range (TopPair.Hom.fst (f j)) \ Subtype.val ⁻¹' X))
  (hfcover : (Subtype.val ⁻¹' X : Set Z) ∪ ⋃ i, range (TopPair.Hom.fst (f i)) = univ)
  (ret : C(Y, Z))
  (G : ((ContinuousMap.inclusion hZY).comp ret).HomotopyRel (ContinuousMap.id Y)
    {y | (y : M) ∈ Z})

omit [Finite ι] [∀ i, TopologicalSpace (B i)] [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℝ (F i)] [∀ i b, AddCommGroup (E i b)] [∀ i b, Module ℝ (E i b)]
  [∀ i b, TopologicalSpace (E i b)] [∀ i, FiberBundle (F i) (E i)]
  [∀ i, VectorBundle ℝ (F i) (E i)] in
private lemma fst_comp_ofSubsetPreimageValIso_inv (i : ι) :
    TopPair.Hom.fst (f i ≫ (TopPair.ofSubsetPreimageValIso (X := TopCat.of M) hXZ).inv) =
      TopPair.Hom.fst (f i) :=
  TopCat.ext fun v ↦ (ConcreteCategory.comp_apply _ _ v).trans
    (TopPair.ofSubsetPreimageValIso_inv_fst_apply (TopPair.Hom.fst (f i) v))

omit [Finite ι] [∀ i, TopologicalSpace (B i)] [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℝ (F i)] [∀ i b, AddCommGroup (E i b)] [∀ i b, Module ℝ (E i b)]
  [∀ i b, TopologicalSpace (E i b)] [∀ i, FiberBundle (F i) (E i)]
  [∀ i, VectorBundle ℝ (F i) (E i)] in
include hdisj in
private lemma pairwise_disjoint_comp_ofSubsetPreimageValIso_inv :
    Pairwise fun i j ↦
      Disjoint
        (range (TopPair.Hom.fst (f i ≫ (TopPair.ofSubsetPreimageValIso (X := TopCat.of M) hXZ).inv))
          \ (Subtype.val ⁻¹' X : Set Z))
        (range (TopPair.Hom.fst (f j ≫ (TopPair.ofSubsetPreimageValIso (X := TopCat.of M) hXZ).inv))
          \ (Subtype.val ⁻¹' X : Set Z)) :=
  fun i j hij ↦ disjoint_left.2 fun _ ⟨hz₁, hzX⟩ ⟨hz₂, _⟩ ↦ disjoint_left.1 (hdisj hij)
    ⟨by rwa [fst_comp_ofSubsetPreimageValIso_inv] at hz₁, hzX⟩
    ⟨by rwa [fst_comp_ofSubsetPreimageValIso_inv] at hz₂, hzX⟩

omit [Finite ι] [∀ i, TopologicalSpace (B i)] [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℝ (F i)] [∀ i b, AddCommGroup (E i b)] [∀ i b, Module ℝ (E i b)]
  [∀ i b, TopologicalSpace (E i b)] [∀ i, FiberBundle (F i) (E i)]
  [∀ i, VectorBundle ℝ (F i) (E i)] in
include hf in
private lemma isClosedEmbedding_fst_comp_ofSubsetPreimageValIso_inv (i : ι) :
    IsClosedEmbedding
      (TopPair.Hom.fst (f i ≫ (TopPair.ofSubsetPreimageValIso (X := TopCat.of M) hXZ).inv)) :=
  (fst_comp_ofSubsetPreimageValIso_inv hXZ (f := f) i).symm ▸ hf i

omit [Finite ι] [∀ i, TopologicalSpace (B i)] [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℝ (F i)] [∀ i b, AddCommGroup (E i b)] [∀ i b, Module ℝ (E i b)]
  [∀ i b, TopologicalSpace (E i b)] [∀ i, FiberBundle (F i) (E i)]
  [∀ i, VectorBundle ℝ (F i) (E i)] in
include hfX in
private lemma mem_gaugeSphereBundle_of_fst_comp_ofSubsetPreimageValIso_inv_mem (i : ι)
    (v : gaugeDiscBundle (ρ i))
    (hv : TopPair.Hom.fst (f i ≫ (TopPair.ofSubsetPreimageValIso (X := TopCat.of M) hXZ).inv) v ∈
      (Subtype.val ⁻¹' X : Set Z)) :
    (v : TotalSpace (F i) (E i)) ∈ gaugeSphereBundle (ρ i) :=
  hfX i v (by rwa [fst_comp_ofSubsetPreimageValIso_inv] at hv)

omit [Finite ι] [∀ i, TopologicalSpace (B i)] [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℝ (F i)] [∀ i b, AddCommGroup (E i b)] [∀ i b, Module ℝ (E i b)]
  [∀ i b, TopologicalSpace (E i b)] [∀ i, FiberBundle (F i) (E i)]
  [∀ i, VectorBundle ℝ (F i) (E i)] in
include hfcover in
private lemma union_iUnion_range_comp_ofSubsetPreimageValIso_inv :
    (Subtype.val ⁻¹' X : Set Z) ∪ ⋃ i, range
      (TopPair.Hom.fst (f i ≫ (TopPair.ofSubsetPreimageValIso (X := TopCat.of M) hXZ).inv)) =
      univ :=
  eq_univ_of_forall fun z ↦ (eq_univ_iff_forall.1 hfcover z).imp_right fun hz ↦ by
    obtain ⟨i, hzi⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨i, by rwa [fst_comp_ofSubsetPreimageValIso_inv]⟩

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] [HasFiniteBiproducts C]

/-- **Thom-pair homology across an ambient strong deformation retract onto an attached disc-bundle
complex.** Let `X ⊆ Z ⊆ Y` be nested subsets of `M` such that `X` is closed in `Z`, `Z` is obtained
from `X` by attaching a finite family of gauge disc bundles `D_{ρᵢ}(Eᵢ)` along `S_{ρᵢ}(Eᵢ)`, and
`Y` strong deformation retracts onto `Z`. Then `⨁ᵢ Hₙ(Eᵢ, (Eᵢ)₀; R) ≅ Hₙ(Y, X; R)`. Across a
Morse–Bott critical level `c`, taking `X = {g ≤ c - ε}`, `Y = {g ≤ c + ε}` and `Z` the lower
sublevel union the attached negative disc bundles computes the relative homology of the sublevel
pair. -/
def singularHomologyIsoThomPairsOfDeformationRetractAttachGaugeDiscBundles (R : C) (n : ℕ) :
    (⨁ fun i ↦ (thomPair (F i) (E i)).singularHomology R n) ≅
      (TopPair.ofInclusion (X := TopCat.of M) (hXZ.trans hZY)).singularHomology R n :=
  singularHomologyIsoThomPairsOfAttachGaugeDiscBundles (Z := Z) (X := Subtype.val ⁻¹' X)
      (f := fun i ↦ f i ≫ (TopPair.ofSubsetPreimageValIso (X := TopCat.of M) hXZ).inv) hρ
      (isClosedEmbedding_fst_comp_ofSubsetPreimageValIso_inv hXZ hf) hX
      (mem_gaugeSphereBundle_of_fst_comp_ofSubsetPreimageValIso_inv_mem hXZ hfX)
      (pairwise_disjoint_comp_ofSubsetPreimageValIso_inv hXZ hdisj)
      (union_iUnion_range_comp_ofSubsetPreimageValIso_inv hXZ hfcover) R n ≪≫
    TopPair.singularHomologyMapIso R (TopPair.ofSubsetPreimageValIso (X := TopCat.of M) hXZ) n ≪≫
    @asIso _ _ _ _ _
      (TopPair.isIso_singularHomologyMap_ofInclusionMap_inclusion_of_homotopyRel
        (X := TopCat.of M) hXZ hZY ret G R n)

@[reassoc (attr := simp)]
theorem singularHomologyMap_gaugeDiscSpherePairMap_comp_ι_isoDeformationRetract_hom
    (R : C) (n : ℕ) (i : ι) :
    TopPair.singularHomologyMap (gaugeDiscSpherePairMap (hρ i)) R n ≫
        biproduct.ι (fun j ↦ (thomPair (F j) (E j)).singularHomology R n) i ≫
          (singularHomologyIsoThomPairsOfDeformationRetractAttachGaugeDiscBundles
            hρ hXZ hZY hf hX hfX hdisj hfcover ret G R n).hom =
      TopPair.singularHomologyMap
        (f i ≫ TopPair.ofInclusionMap hXZ (hXZ.trans hZY) (ContinuousMap.inclusion hZY)
          fun _ hx ↦ by simpa using hx) R n := by
  have := TopPair.isIso_singularHomologyMap_ofInclusionMap_inclusion_of_homotopyRel
    (X := TopCat.of M) hXZ hZY ret G R n
  rw [singularHomologyIsoThomPairsOfDeformationRetractAttachGaugeDiscBundles, Iso.trans_hom,
    Iso.trans_hom, TopPair.singularHomologyMapIso_hom, asIso_hom,
    singularHomologyMap_gaugeDiscSpherePairMap_comp_ι_isoThomPairs_hom_assoc,
    ← TopPair.singularHomologyMap_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← TopPair.singularHomologyMap_comp]

include hρ hf hX hfX hdisj hfcover G in
/-- **Attaching a finite family of gauge disc bundles inside an ambient strong deformation retract
induces direct-sum isomorphisms on relative singular homology.** Let `X ⊆ Z ⊆ Y` be nested subsets
of `M` such that `X` is closed in `Z`, `Z` is obtained from `X` by attaching a finite family of
gauge disc bundles `D_{ρᵢ}(Eᵢ)` along `S_{ρᵢ}(Eᵢ)` through `fᵢ`, and `Y` strong deformation
retracts onto `Z`. Then the maps `fᵢ` followed by the inclusion `(Z, X) ⟶ (Y, X)` induce an
isomorphism `⨁ᵢ Hₙ(D_{ρᵢ}(Eᵢ), S_{ρᵢ}(Eᵢ); R) ≅ Hₙ(Y, X; R)` in every degree. -/
theorem isIso_biproductDesc_singularHomologyMap_of_homotopyRel_attach_gaugeDiscBundles
    (R : C) (n : ℕ) :
    IsIso (biproduct.desc fun i ↦ TopPair.singularHomologyMap
      (f i ≫ TopPair.ofInclusionMap hXZ (hXZ.trans hZY) (ContinuousMap.inclusion hZY)
        fun _ hx ↦ by simpa using hx) R n) := by
  have (i : ι) := isIso_singularHomologyMap_gaugeDiscSpherePairMap (hρ i) R n
  -- The map factors through the Thom pairs, by the isomorphism of disc-sphere pairs with Thom pairs
  -- on each summand.
  have h : (biproduct.desc fun i ↦ TopPair.singularHomologyMap
      (f i ≫ TopPair.ofInclusionMap hXZ (hXZ.trans hZY) (ContinuousMap.inclusion hZY)
        fun _ hx ↦ by simpa using hx) R n) =
      (biproduct.mapIso fun i ↦
          asIso (TopPair.singularHomologyMap (gaugeDiscSpherePairMap (hρ i)) R n)).hom ≫
        (singularHomologyIsoThomPairsOfDeformationRetractAttachGaugeDiscBundles
          hρ hXZ hZY hf hX hfX hdisj hfcover ret G R n).hom := by
    ext i
    simp
  rw [h]
  infer_instance

omit [HasFiniteBiproducts C] in
include hρ hf hX hfX hdisj hfcover G in
/-- **Attaching a finite family of gauge disc bundles inside an ambient strong deformation retract
induces direct-sum isomorphisms on relative singular cohomology.** Under the hypotheses of
`TauCeti.isIso_biproductDesc_singularHomologyMap_of_homotopyRel_attach_gaugeDiscBundles`, the maps
`fᵢ` followed by the inclusion `(Z, X) ⟶ (Y, X)` induce an isomorphism
`Hⁿ(Y, X; R, N) ≅ ⨁ᵢ Hⁿ(D_{ρᵢ}(Eᵢ), S_{ρᵢ}(Eᵢ); R, N)` in every degree. -/
theorem isIso_biproductLift_singularCohomologyMap_of_homotopyRel_attach_gaugeDiscBundles
    (R : C) (k : Type*) [Ring k] [Linear k C] (N : C) (n : ℕ) :
    IsIso (biproduct.lift fun i ↦ TopPair.singularCohomologyMap (R := R) (k := k) (M := N)
      (f i ≫ TopPair.ofInclusionMap hXZ (hXZ.trans hZY) (ContinuousMap.inclusion hZY)
        fun _ hx ↦ by simpa using hx) n) := by
  set e := TopPair.ofSubsetPreimageValIso (X := TopCat.of M) hXZ
  have := isIso_biproductLift_singularCohomologyMap_of_attach_gaugeDiscBundles
    (f := fun i ↦ f i ≫ e.inv) hρ (isClosedEmbedding_fst_comp_ofSubsetPreimageValIso_inv hXZ hf) hX
    (mem_gaugeSphereBundle_of_fst_comp_ofSubsetPreimageValIso_inv_mem hXZ hfX)
    (pairwise_disjoint_comp_ofSubsetPreimageValIso_inv hXZ hdisj)
    (union_iUnion_range_comp_ofSubsetPreimageValIso_inv hXZ hfcover) R k N n
  have := TopPair.isIso_singularCohomologyMap_ofInclusionMap_inclusion_of_homotopyRel
    (X := TopCat.of M) hXZ hZY ret G R k N n
  -- Read `(Z, X)` as the pair of `Z` and the preimage of `X`, and then include it into `(Y, X)`.
  have h : (biproduct.lift fun i ↦ TopPair.singularCohomologyMap (R := R) (k := k) (M := N)
      (f i ≫ TopPair.ofInclusionMap hXZ (hXZ.trans hZY) (ContinuousMap.inclusion hZY)
        fun _ hx ↦ by simpa using hx) n) =
      TopPair.singularCohomologyMap (TopPair.ofInclusionMap hXZ (hXZ.trans hZY)
          (ContinuousMap.inclusion hZY) fun _ hx ↦ by simpa using hx) n ≫
        (TopPair.singularCohomologyMapIso R k N e n).hom ≫
          biproduct.lift fun i ↦ TopPair.singularCohomologyMap (f i ≫ e.inv) n := by
    ext i
    simp only [biproduct.lift_π, Category.assoc, TopPair.singularCohomologyMapIso_hom]
    rw [← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [h]
  infer_instance

end DeformationRetract

section AttachedImages

variable {Y : Type w} [TopologicalSpace Y] {A T : Set Y} {D : ι → Set Y}
  {g : ∀ i, TotalSpace (F i) (E i) → Y}

omit [Finite ι] [∀ i, TopologicalSpace (B i)] [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℝ (F i)] [∀ i b, AddCommGroup (E i b)] [∀ i b, Module ℝ (E i b)]
  [∀ i b, TopologicalSpace (E i b)] [∀ i, FiberBundle (F i) (E i)]
  [∀ i, VectorBundle ℝ (F i) (E i)] in
/-- Attaching finitely many disc bundles, for subsets of an ambient space: if each `gᵢ` restricts
to a closed embedding of `D_{ρᵢ}(Eᵢ)` with image `Dᵢ`, sending a point of `D_{ρᵢ}(Eᵢ)` into `A`
exactly when it lies in `S_{ρᵢ}(Eᵢ)`, the images being pairwise disjoint outside `A`, then for
`A ⊆ Z ⊆ A ∪ ⋃ᵢ Dᵢ` with every `Dᵢ ⊆ Z` the `gᵢ` induce maps of pairs
`(D_{ρᵢ}(Eᵢ), S_{ρᵢ}(Eᵢ)) ⟶ (Z, A)` which attach the disc bundles to `A` inside `Z`. -/
private lemma exists_attach_gaugeDiscBundles_subset {Z : Set Y} (hAZ : A ⊆ Z)
    (hDZ : ∀ i, D i ⊆ Z) (hZ : Z ⊆ A ∪ ⋃ i, D i)
    (hg : ∀ i, IsClosedEmbedding ((gaugeDiscBundle (ρ i)).domRestrict (g i)))
    (hgD : ∀ i, g i '' gaugeDiscBundle (ρ i) = D i)
    (hgA : ∀ i, ∀ v ∈ gaugeDiscBundle (ρ i), g i v ∈ A ↔ v ∈ gaugeSphereBundle (ρ i))
    (hdisj : Pairwise fun i j ↦ Disjoint (D i \ A) (D j \ A)) :
    ∃ f : ∀ i, gaugeDiscSpherePair (ρ i) ⟶ TopPair.ofInclusion (X := TopCat.of Y) hAZ,
      (∀ i (v : gaugeDiscBundle (ρ i)), Subtype.val (TopPair.Hom.fst (f i) v) = g i v) ∧
      (∀ i, IsClosedEmbedding (TopPair.Hom.fst (f i))) ∧
      (∀ i (v : gaugeDiscBundle (ρ i)), TopPair.Hom.fst (f i) v ∈ (Subtype.val ⁻¹' A : Set Z) →
        (v : TotalSpace (F i) (E i)) ∈ gaugeSphereBundle (ρ i)) ∧
      (Pairwise fun i j ↦ Disjoint (range (TopPair.Hom.fst (f i)) \ Subtype.val ⁻¹' A)
        (range (TopPair.Hom.fst (f j)) \ Subtype.val ⁻¹' A)) ∧
      (Subtype.val ⁻¹' A : Set Z) ∪ ⋃ i, range (TopPair.Hom.fst (f i)) = univ := by
  have hgD' (i : ι) (v : gaugeDiscBundle (ρ i)) : g i v ∈ D i :=
    hgD i ▸ mem_image_of_mem (g i) v.property
  -- The corestriction `φ i` of `gᵢ` to `Z`.
  let φ (i : ι) : C(gaugeDiscBundle (ρ i), Z) :=
    ⟨fun v ↦ ⟨g i v, hDZ i (hgD' i v)⟩, (hg i).continuous.subtype_mk _⟩
  let f (i : ι) : gaugeDiscSpherePair (ρ i) ⟶ TopPair.ofInclusion (X := TopCat.of Y) hAZ :=
    TopPair.ofInclusionMap (X := TopCat.of (TotalSpace (F i) (E i))) (Y := TopCat.of Y)
      (gaugeSphereBundle_subset_gaugeDiscBundle (ρ i)) hAZ (φ i)
      fun v hv ↦ (hgA i v v.property).2 hv
  have hfst (i : ι) : ⇑(TopPair.Hom.fst (f i)) = φ i :=
    funext fun v ↦ TopPair.ofInclusionMap_fst_apply _ _ v
  have hrange (i : ι) : range (TopPair.Hom.fst (f i)) = Subtype.val ⁻¹' D i := by
    rw [hfst]
    refine Subset.antisymm (range_subset_iff.2 fun v ↦ hgD' i v) fun z hz ↦ ?_
    obtain ⟨v, hv, hvz⟩ := (hgD i).symm ▸ hz
    exact ⟨⟨v, hv⟩, Subtype.ext hvz⟩
  refine ⟨f, fun i v ↦ congrArg Subtype.val (congrFun (hfst i) v), fun i ↦ ?_, fun i v hv ↦ ?_,
    fun i j hij ↦ ?_, ?_⟩
  · rw [hfst]
    exact IsClosedEmbedding.of_comp IsEmbedding.subtypeVal (hg i)
  · rw [hfst] at hv
    exact (hgA i v v.property).1 hv
  · refine disjoint_left.2 fun z hzi hzj ↦ ?_
    rw [mem_sdiff, hrange] at hzi hzj
    exact disjoint_left.1 (hdisj hij) ⟨hzi.1, hzi.2⟩ ⟨hzj.1, hzi.2⟩
  · refine eq_univ_of_forall fun z ↦ (hZ z.property).imp id fun hz ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    obtain ⟨v, hv, hvz⟩ := (hgD i).symm ▸ hi
    exact mem_iUnion.2 ⟨i, ⟨v, hv⟩, (congrFun (hfst i) ⟨v, hv⟩).trans (Subtype.ext hvz)⟩

include hρ in
/-- **A strong deformation retract onto finitely many attached disc bundles.** Let `ρᵢ` be fibre
gauges on real vector bundles `Eᵢ → Bᵢ` (`i : ι`, `[Finite ι]`), let `A ⊆ T` be subsets of a space
`Y` with `A` closed, and let each `gᵢ` restrict to a closed embedding of the disc bundle
`D_{ρᵢ}(Eᵢ)` into `Y` with image a subset `Dᵢ` of `T`, sending a point of `D_{ρᵢ}(Eᵢ)` into `A`
exactly when it lies in the sphere bundle `S_{ρᵢ}(Eᵢ)`, the images being pairwise disjoint outside
`A`. If `T` strong deformation retracts onto `A ∪ ⋃ᵢ Dᵢ`, through a retraction `r` and a homotopy
`G` from it to the identity fixing `A ∪ ⋃ᵢ Dᵢ`, then the `gᵢ` induce maps of pairs
`ψᵢ : (D_{ρᵢ}(Eᵢ), S_{ρᵢ}(Eᵢ)) ⟶ (T, A)` which together induce isomorphisms
`⨁ᵢ Hₙ(D_{ρᵢ}(Eᵢ), S_{ρᵢ}(Eᵢ)) ≅ Hₙ(T, A)` on relative singular homology and
`Hⁿ(T, A) ≅ ⨁ᵢ Hⁿ(D_{ρᵢ}(Eᵢ), S_{ρᵢ}(Eᵢ))` on relative singular cohomology, with arbitrary
coefficients, in every degree.

For a single disc bundle this is `TauCeti.exists_isIso_of_homotopyRel_attach_discBundle`. -/
theorem exists_isIso_of_homotopyRel_attach_gaugeDiscBundles (hAT : A ⊆ T) (hA : IsClosed A)
    (hg : ∀ i, IsClosedEmbedding ((gaugeDiscBundle (ρ i)).domRestrict (g i)))
    (hgD : ∀ i, g i '' gaugeDiscBundle (ρ i) = D i) (hDT : ∀ i, D i ⊆ T)
    (hgA : ∀ i, ∀ v ∈ gaugeDiscBundle (ρ i), g i v ∈ A ↔ v ∈ gaugeSphereBundle (ρ i))
    (hdisj : Pairwise fun i j ↦ Disjoint (D i \ A) (D j \ A))
    (r : C(T, ↥(T ∩ (A ∪ ⋃ i, D i))))
    (G : ((ContinuousMap.inclusion inter_subset_left).comp r).HomotopyRel (ContinuousMap.id T)
      {x | (x : Y) ∈ A ∪ ⋃ i, D i}) :
    ∃ ψ : ∀ i, gaugeDiscSpherePair (ρ i) ⟶ TopPair.ofInclusion (X := TopCat.of Y) hAT,
      (∀ i (v : gaugeDiscBundle (ρ i)), Subtype.val (TopPair.Hom.fst (ψ i) v) = g i v) ∧
      (∀ {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] [HasFiniteBiproducts C]
        (R : C) (n : ℕ), IsIso (biproduct.desc fun i ↦ TopPair.singularHomologyMap (ψ i) R n)) ∧
      ∀ {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
        (k : Type*) [Ring k] [Linear k C] (N : C) (n : ℕ),
        IsIso (biproduct.lift fun i ↦
          TopPair.singularCohomologyMap (R := R) (k := k) (M := N) (ψ i) n) := by
  have hAZ : A ⊆ T ∩ (A ∪ ⋃ i, D i) := fun x hx ↦ ⟨hAT hx, Or.inl hx⟩
  have hZT : T ∩ (A ∪ ⋃ i, D i) ⊆ T := inter_subset_left
  -- Corestricted to `T ∩ (A ∪ ⋃ᵢ Dᵢ)`, the `gᵢ` attach the disc bundles to `A` there.
  obtain ⟨f, hfv, hf, hfX, hdisj', hfcover⟩ := exists_attach_gaugeDiscBundles_subset hAZ
    (fun i x hx ↦ ⟨hDT i hx, Or.inr (mem_iUnion.2 ⟨i, hx⟩)⟩) inter_subset_right hg hgD hgA hdisj
  -- `T` deformation retracts onto `T ∩ (A ∪ ⋃ᵢ Dᵢ)`.
  have hset : {x : T | (x : Y) ∈ T ∩ (A ∪ ⋃ i, D i)} = {x : T | (x : Y) ∈ A ∪ ⋃ i, D i} := by
    ext x
    exact ⟨And.right, fun h ↦ ⟨x.property, h⟩⟩
  refine ⟨fun i ↦ f i ≫ TopPair.ofInclusionMap hAZ (hAZ.trans hZT) (ContinuousMap.inclusion hZT)
      fun _ hx ↦ by simpa using hx, fun i v ↦ ?_, fun R n ↦ ?_, fun R k _ _ N n ↦ ?_⟩
  · have h₁ := TopPair.ofInclusionMap_fst_apply (X := TopCat.of Y) (Y := TopCat.of Y)
      (hst := hAZ) (hst' := hAZ.trans hZT) (ContinuousMap.inclusion hZT)
      (fun _ hx ↦ by simpa using hx) (TopPair.Hom.fst (f i) v)
    exact (congrArg Subtype.val h₁).trans (hfv i v)
  · exact isIso_biproductDesc_singularHomologyMap_of_homotopyRel_attach_gaugeDiscBundles
      hρ hAZ hZT hf (hA.preimage continuous_subtypeVal) hfX hdisj' hfcover r (hset ▸ G) R n
  · exact isIso_biproductLift_singularCohomologyMap_of_homotopyRel_attach_gaugeDiscBundles
      hρ hAZ hZT hf (hA.preimage continuous_subtypeVal) hfX hdisj' hfcover r (hset ▸ G) R k N n

end AttachedImages

end FamilyDecompositions

/-! ### Deformation retracts with an attached disc bundle -/

section DiscBundle

variable {B : Type w} {F : Type*} {E : B → Type w} {ρ : TotalSpace F E → ℝ}
variable [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E] {Y : Type w} [TopologicalSpace Y] {A T D : Set Y}
  {g : TotalSpace F E → Y}
  (hρ : IsFiberGauge ρ) (hAT : A ⊆ T) (hA : IsClosed A)
  (hg : IsClosedEmbedding ((gaugeDiscBundle ρ).domRestrict g)) (hgD : g '' gaugeDiscBundle ρ = D)
  (hDT : D ⊆ T) (hgA : ∀ v ∈ gaugeDiscBundle ρ, g v ∈ A ↔ v ∈ gaugeSphereBundle ρ)
  (r : C(T, ↥(T ∩ (A ∪ D))))
  (G : ((ContinuousMap.inclusion inter_subset_left).comp r).HomotopyRel (ContinuousMap.id T)
    {x | (x : Y) ∈ A ∪ D})

include hρ hA hg hgD hDT hgA G in
/-- **A deformation retract onto a disc bundle attachment, in homology and cohomology.** Under the
hypotheses of `TauCeti.exists_isIso_singularHomologyMap_of_homotopyRel_attach_discBundle`, `g`
induces a single map of pairs `(D_ρ(E), S_ρ(E)) ⟶ (T, A)` which is an isomorphism on relative
singular homology and on relative singular cohomology, with arbitrary coefficients, in every
degree. -/
theorem exists_isIso_of_homotopyRel_attach_discBundle :
    ∃ ψ : gaugeDiscSpherePair ρ ⟶ TopPair.ofInclusion (X := TopCat.of Y) hAT,
      (∀ v : gaugeDiscBundle ρ, Subtype.val (TopPair.Hom.fst ψ v) = g v) ∧
      (∀ {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (n : ℕ),
        IsIso (TopPair.singularHomologyMap ψ R n)) ∧
      ∀ {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
        (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ),
        IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) ψ n) := by
  -- This is the case of a family indexed by `Unit`.
  revert r G
  rw [← iUnion_const (ι := Unit) D]
  intro r G
  obtain ⟨ψ, hψ, hhom, hcohom⟩ := exists_isIso_of_homotopyRel_attach_gaugeDiscBundles (ι := Unit)
    (D := fun _ ↦ D) (fun _ ↦ hρ) hAT hA (fun _ ↦ hg) (fun _ ↦ hgD) (fun _ ↦ hDT) (fun _ ↦ hgA)
    Subsingleton.pairwise r G
  refine ⟨ψ (), hψ (), fun {C} _ _ _ R n ↦ ?_, fun R k _ _ M n ↦ ?_⟩
  · have := Abelian.hasFiniteBiproducts (C := C)
    have h₁ := hhom R n
    rwa [isIso_biproductDesc_iff_of_unique] at h₁
  · have h₁ := hcohom R k M n
    rwa [isIso_biproductLift_iff_of_unique] at h₁

include hρ hA hg hgD hDT hgA G in
/-- **A deformation retract onto a disc bundle attachment.** Let `ρ` be a fibre gauge on a real
vector bundle `E → B`, for instance a fibre norm which is continuous on the total space, let
`A ⊆ T` be subsets of a space `Y` with `A` closed, and let `g` restrict to a closed embedding of the
disc bundle `D_ρ(E)` into `Y` with image a subset `D` of `T`, sending a point of `D_ρ(E)` into `A`
exactly when it lies in the sphere bundle `S_ρ(E)`. If `T` strong deformation retracts onto
`A ∪ D`, through a retraction `r` and a homotopy `G` from it to the identity fixing `A ∪ D`, then
`g` induces a map of pairs `(D_ρ(E), S_ρ(E)) ⟶ (T, A)` which is an isomorphism
`Hₙ(D_ρ(E), S_ρ(E)) ≅ Hₙ(T, A)` on relative singular homology, with coefficients in any abelian
category with coproducts, in every degree. -/
theorem exists_isIso_singularHomologyMap_of_homotopyRel_attach_discBundle :
    ∃ ψ : gaugeDiscSpherePair ρ ⟶ TopPair.ofInclusion (X := TopCat.of Y) hAT,
      (∀ v : gaugeDiscBundle ρ, Subtype.val (TopPair.Hom.fst ψ v) = g v) ∧
      ∀ {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (n : ℕ),
        IsIso (TopPair.singularHomologyMap ψ R n) := by
  -- The universe of the unused cohomology coefficient ring is irrelevant; take it to be `0`.
  obtain ⟨ψ, hψ, hhom, -⟩ := exists_isIso_of_homotopyRel_attach_discBundle.{_, _, _, _, 0} hρ
    hAT hA hg hgD hDT hgA r G
  exact ⟨ψ, hψ, hhom⟩

include hρ hA hg hgD hDT hgA G in
/-- **A deformation retract onto a disc bundle attachment, in cohomology.** Under the hypotheses of
`TauCeti.exists_isIso_singularHomologyMap_of_homotopyRel_attach_discBundle`, `g` induces a map of
pairs `(D_ρ(E), S_ρ(E)) ⟶ (T, A)` which is an isomorphism `Hⁿ(T, A) ≅ Hⁿ(D_ρ(E), S_ρ(E))` on
relative singular cohomology, with arbitrary coefficients, in every degree. -/
theorem exists_isIso_singularCohomologyMap_of_homotopyRel_attach_discBundle :
    ∃ ψ : gaugeDiscSpherePair ρ ⟶ TopPair.ofInclusion (X := TopCat.of Y) hAT,
      (∀ v : gaugeDiscBundle ρ, Subtype.val (TopPair.Hom.fst ψ v) = g v) ∧
      ∀ {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
        (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ),
        IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) ψ n) := by
  obtain ⟨ψ, hψ, -, hcohom⟩ := exists_isIso_of_homotopyRel_attach_discBundle hρ hAT hA hg hgD
    hDT hgA r G
  exact ⟨ψ, hψ, hcohom⟩

end DiscBundle

end

end TauCeti
