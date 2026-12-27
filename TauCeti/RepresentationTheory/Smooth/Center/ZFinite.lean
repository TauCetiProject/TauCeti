/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Center.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.RepresentationTheory.Rep.ChangeOfGroup
import TauCeti.RepresentationTheory.Smooth.Invariants.Exact

/-!
# Z-finite smooth representations

For a smooth representation `V` of a topological group `G` over a commutative ring `A`, the smooth
centre `Z(G, A)` acts on `V` by `A`-linear endomorphisms. Its image `Z_V` in `End_A(V)` is
`TauCeti.SmoothRep.centerImage V`, and `V` is **Z-finite** (`TauCeti.SmoothRep.IsZFinite`) when
`Z_V` is an `A`-algebra of finite type and the invariants `V^K` of every compact open subgroup `K`
form a finitely generated `Z_V`-module. The image is used because the whole centre can be infinitely
generated. This is the finiteness property over the centre that passes to subquotients.

## Main definitions

* `TauCeti.SmoothRep.centerImage`: the image `Z_V` of the smooth centre under its action
  `TauCeti.SmoothRep.centerActionHom` on `V`.
* `TauCeti.SmoothRep.centerImageMap`: the homomorphism `Z_V → Z_W` when every central element that
  vanishes on `V` vanishes on `W`.
* `TauCeti.SmoothRep.centerInvariants`: the invariants `V^U` as a `Z_V`-submodule.
* `TauCeti.SmoothRep.IsZFinite`: Z-finiteness.

## Main results

* `TauCeti.SmoothRep.IsZFinite.of_injective`: for Noetherian `A`, Z-finiteness passes to
  subrepresentations.
* `TauCeti.SmoothRep.IsZFinite.of_surjective`: for Noetherian `A` and a group with arbitrarily
  small compact open subgroups of invertible pro-order, it passes to quotients.
* `TauCeti.SmoothRep.isZFinite_of_isAdmissible`: an admissible representation with `Z_V` of finite
  type is Z-finite.
* `TauCeti.SmoothRep.isZFinite_iff_of_iso`: Z-finiteness is invariant under isomorphism.
* `TauCeti.SmoothRep.isZFinite_iff_finite_of_isTrivial`: for a trivial representation of a group
  with a compact open subgroup, Z-finite means finitely generated over `A`.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Finiteness for Hecke algebras of p-adic
  groups*, arXiv:2203.04929, Lemma 3.1.
-/

public section

universe u v w

open CategoryTheory

namespace TauCeti

namespace SmoothRep

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]

/-- The image `Z_V` of the smooth centre in the `A`-linear endomorphisms of `V`. -/
noncomputable def centerImage (V : SmoothRep.{w} A G) : Subalgebra A (Module.End A V.obj) :=
  V.centerActionHom.range

/-- An endomorphism lies in `Z_V` when it is the action of an element of the smooth centre. -/
@[simp]
theorem mem_centerImage {V : SmoothRep.{w} A G} {f : Module.End A V.obj} :
    f ∈ V.centerImage ↔ ∃ z, V.centerActionHom z = f :=
  (Iff.rfl)

/-- The image of the smooth centre in `End_A(V)` is commutative. -/
instance (V : SmoothRep.{w} A G) : IsMulCommutative V.centerImage :=
  V.centerActionHom.rangeRestrict_surjective.isMulCommutative

open scoped IsMulCommutative in
/-- The commutative ring structure of `Z_V`. -/
noncomputable instance (V : SmoothRep.{w} A G) : CommRing V.centerImage :=
  inferInstance

section Map

variable {V W : SmoothRep.{w} A G}
  (h : ∀ z : SmoothCenter.{w} A G, V.centerActionHom z = 0 → W.centerActionHom z = 0)

/-- The homomorphism `Z_V → Z_W` sending the action of a central element on `V` to its action on
`W`, defined when every central element that vanishes on `V` vanishes on `W`. -/
noncomputable def centerImageMap : V.centerImage →ₐ[A] W.centerImage :=
  AlgHom.liftOfSurjective V.centerActionHom.rangeRestrict
    V.centerActionHom.rangeRestrict_surjective W.centerActionHom.rangeRestrict
    fun z hz ↦ Subtype.ext (h z (congrArg Subtype.val hz))

/-- `centerImageMap` sends the action of `z` on `V` to the action of `z` on `W`. -/
@[simp]
theorem coe_centerImageMap (z : SmoothCenter.{w} A G)
    (hz : V.centerActionHom z ∈ V.centerImage) :
    (centerImageMap h ⟨_, hz⟩ : Module.End A W.obj) = W.centerActionHom z :=
  congrArg Subtype.val (AlgHom.liftOfSurjective_apply _ _ _ _ z)

/-- The homomorphism `Z_V → Z_W` is surjective. -/
theorem centerImageMap_surjective : Function.Surjective (centerImageMap h) :=
  AlgHom.liftOfSurjective_surjective _ _ _ _ W.centerActionHom.rangeRestrict_surjective

/-- An element of `Z_V` and its image in `Z_W` are the actions of one central element. -/
theorem exists_centerActionHom_eq (a : V.centerImage) :
    ∃ z, V.centerActionHom z = a ∧ W.centerActionHom z = centerImageMap h a := by
  obtain ⟨z, hz⟩ := mem_centerImage.1 a.property
  obtain rfl : a = ⟨_, mem_centerImage.2 ⟨z, rfl⟩⟩ := Subtype.ext hz.symm
  exact ⟨z, rfl, (coe_centerImageMap h z _).symm⟩

/-- A morphism `f : V ⟶ W` intertwines the action of `Z_V` with that of `Z_W`. -/
theorem centerImageMap_apply_hom (f : V ⟶ W) (a : V.centerImage) (x : V.obj) :
    (centerImageMap h a : Module.End A W.obj) (f.hom.hom x) =
      f.hom.hom ((a : Module.End A V.obj) x) := by
  obtain ⟨z, hV, hW⟩ := exists_centerActionHom_eq h a
  simp only [← hV, ← hW, centerActionHom_apply, SmoothCenter.naturality_apply]

/-- A morphism `f : W ⟶ V` in the direction opposite to `Z_V → Z_W` intertwines the two actions. -/
theorem hom_centerImageMap_apply (f : W ⟶ V) (a : V.centerImage) (x : W.obj) :
    f.hom.hom ((centerImageMap h a : Module.End A W.obj) x) =
      (a : Module.End A V.obj) (f.hom.hom x) := by
  obtain ⟨z, hV, hW⟩ := exists_centerActionHom_eq h a
  rw [← hV, ← hW, centerActionHom_apply, centerActionHom_apply,
    SmoothCenter.naturality_apply]

end Map

/-- The invariants `V^U` of a subgroup `U`, as a module over the image `Z_V` of the smooth
centre. -/
noncomputable def centerInvariants (V : SmoothRep.{w} A G) (U : Subgroup G) :
    Submodule V.centerImage V.obj where
  carrier := Representation.invariants (V.obj.ρ.comp U.subtype)
  add_mem' hx hy := add_mem hx hy
  zero_mem' := zero_mem _
  smul_mem' a x hx := by
    obtain ⟨z, hz⟩ := mem_centerImage.1 a.property
    rw [Subalgebra.smul_def, Module.End.smul_def, ← hz, centerActionHom_apply]
    exact Representation.mem_invariants_comp_subtype_iff.2 <|
      (Representation.mem_invariants_comp_subtype_iff.1 hx).trans
        ((z.app V).hom.hom.stabilizer_le x)

/-- The elements of `centerInvariants V U` are the `U`-invariant vectors of `V`. -/
@[simp]
theorem mem_centerInvariants {V : SmoothRep.{w} A G} {U : Subgroup G} {x : V.obj} :
    x ∈ V.centerInvariants U ↔ x ∈ Representation.invariants (V.obj.ρ.comp U.subtype) :=
  (Iff.rfl)

/-- Morphisms of smooth representations preserve invariants. -/
theorem hom_mem_centerInvariants {V W : SmoothRep.{w} A G} (f : V ⟶ W) {U : Subgroup G}
    {x : V.obj} (hx : x ∈ V.centerInvariants U) : f.hom.hom x ∈ W.centerInvariants U :=
  mem_centerInvariants.2 <| Representation.mem_invariants_comp_subtype_iff.2 <|
    (Representation.mem_invariants_comp_subtype_iff.1 (mem_centerInvariants.1 hx)).trans
      (f.hom.hom.stabilizer_le x)

/-- If `f : V ⟶ Q` is surjective and every `U`-invariant vector of `Q` lifts to a `U`-invariant
vector of `V`, then finiteness of `V^U` over `Z_V` gives finiteness of `Q^U` over `Z_Q`. -/
private theorem finite_centerInvariants_of_surjective {V Q : SmoothRep.{w} A G} (f : V ⟶ Q)
    (hf : Function.Surjective f.hom.hom) (U : Subgroup G)
    [Module.Finite V.centerImage (V.centerInvariants U)]
    (hU : ∀ y ∈ Q.centerInvariants U, ∃ x ∈ V.centerInvariants U, f.hom.hom x = y) :
    Module.Finite Q.centerImage (Q.centerInvariants U) := by
  have hker := centerActionHom_eq_zero_of_surjective f hf
  have : RingHomSurjective (centerImageMap hker).toRingHom := ⟨centerImageMap_surjective hker⟩
  let j : V.centerInvariants U →ₛₗ[(centerImageMap hker).toRingHom] Q.centerInvariants U :=
    { toFun x := ⟨f.hom.hom x.val, hom_mem_centerInvariants f x.property⟩
      map_add' x y := Subtype.ext (map_add f.hom.hom x.val y.val)
      map_smul' a x := Subtype.ext <| by
        simp only [Submodule.coe_smul, Subalgebra.smul_def, Module.End.smul_def,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact (centerImageMap_apply_hom hker f a x.val).symm }
  refine Module.Finite.of_surjective j fun y ↦ ?_
  obtain ⟨x, hx, hxy⟩ := hU y.val y.property
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/-- A smooth representation `V` is **Z-finite** when the image `Z_V` of the smooth centre in
`End_A(V)` is an `A`-algebra of finite type and `V^K` is a finitely generated `Z_V`-module for every
compact open subgroup `K`. -/
class IsZFinite (V : SmoothRep.{w} A G) : Prop where
  finiteType : Algebra.FiniteType A V.centerImage
  finite_invariants (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    Module.Finite V.centerImage (V.centerInvariants K)

/-- `V` is Z-finite exactly when `Z_V` is of finite type and every `V^K`, for compact open `K`,
is finite over `Z_V`. -/
theorem isZFinite_iff (V : SmoothRep.{w} A G) :
    V.IsZFinite ↔ Algebra.FiniteType A V.centerImage ∧ ∀ K : OpenSubgroup G,
      IsCompact (K : Set G) → Module.Finite V.centerImage (V.centerInvariants K) :=
  ⟨fun h ↦ ⟨h.finiteType, h.finite_invariants⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- **Z-finiteness passes to subrepresentations** when the coefficient ring is Noetherian. -/
theorem IsZFinite.of_injective [IsNoetherianRing A] {W V : SmoothRep.{w} A G} [V.IsZFinite]
    (f : W ⟶ V) (hf : Function.Injective f.hom.hom) : W.IsZFinite := by
  have hker := centerActionHom_eq_zero_of_injective f hf
  have := IsZFinite.finiteType (V := V)
  have : IsNoetherianRing V.centerImage := Algebra.FiniteType.isNoetherianRing A _
  refine ⟨Algebra.FiniteType.of_surjective (centerImageMap hker) (centerImageMap_surjective hker),
    fun K hK ↦ ?_⟩
  have := IsZFinite.finite_invariants (V := V) K hK
  let : Algebra V.centerImage W.centerImage := (centerImageMap hker).toRingHom.toAlgebra
  let : Module V.centerImage (W.centerInvariants K) :=
    Module.compHom _ (centerImageMap hker).toRingHom
  -- `Module.compHom` defines the action of `Z_V` through `centerImageMap hker`, hence `rfl`.
  have : IsScalarTower V.centerImage W.centerImage (W.centerInvariants K) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let i : W.centerInvariants K →ₗ[V.centerImage] V.centerInvariants K :=
    { toFun x := ⟨f.hom.hom x.val, hom_mem_centerInvariants f x.property⟩
      map_add' x y := Subtype.ext (map_add f.hom.hom x.val y.val)
      map_smul' a x := Subtype.ext <| by
        rw [← algebraMap_smul W.centerImage a x, RingHom.algebraMap_toAlgebra]
        simp only [Submodule.coe_smul, Subalgebra.smul_def, Module.End.smul_def,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply]
        exact hom_centerImageMap_apply hker f a x.val }
  have : Module.Finite V.centerImage (W.centerInvariants K) :=
    Module.Finite.of_injective i fun x y hxy ↦ Subtype.ext (hf (congrArg Subtype.val hxy))
  exact Module.Finite.of_restrictScalars_finite V.centerImage _ _

/-- **Z-finiteness passes to quotients** when the coefficient ring is Noetherian and `G` has
arbitrarily small compact open subgroups of invertible pro-order. -/
theorem IsZFinite.of_surjective [IsNoetherianRing A] [SeparatelyContinuousMul G]
    (hG : HasCofinalUnitProOrder A G) {V Q : SmoothRep.{w} A G} [V.IsZFinite]
    (f : V ⟶ Q) (hf : Function.Surjective f.hom.hom) : Q.IsZFinite := by
  have hker := centerActionHom_eq_zero_of_surjective f hf
  have := IsZFinite.finiteType (V := V)
  have hQ : Algebra.FiniteType A Q.centerImage :=
    Algebra.FiniteType.of_surjective (centerImageMap hker) (centerImageMap_surjective hker)
  have : IsNoetherianRing Q.centerImage := Algebra.FiniteType.isNoetherianRing A _
  refine ⟨hQ, fun K _ ↦ ?_⟩
  obtain ⟨K', hK', hU, hle⟩ := hG.exists_openSubgroup_subset (K.isOpen.mem_nhds (one_mem K))
  have : CompactSpace (K' : Subgroup G) := isCompact_iff_compactSpace.1 hK'
  have := IsZFinite.finite_invariants (V := V) K' hK'
  have : Module.Finite Q.centerImage (Q.centerInvariants K') :=
    finite_centerInvariants_of_surjective f hf K' fun y hy ↦ by
      obtain ⟨x, hx⟩ := invariantsFunctor_map_surjective (K' : Subgroup G) hU f hf
        ⟨y, mem_centerInvariants.1 hy⟩
      exact ⟨x.val, mem_centerInvariants.2 x.property,
        (coe_invariantsFunctor_map_hom_apply _ f x).symm.trans (congrArg Subtype.val hx)⟩
  have hKK' : Q.centerInvariants K ≤ Q.centerInvariants K' := fun y hy ↦
    mem_centerInvariants.2 <|
      Representation.invariants_comp_subtype_antitone hle (mem_centerInvariants.1 hy)
  have := isNoetherian_of_le hKK'
  infer_instance

/-- **Z-finiteness is invariant under isomorphism** of smooth representations. -/
theorem isZFinite_iff_of_iso {V W : SmoothRep.{w} A G} (e : V ≅ W) :
    V.IsZFinite ↔ W.IsZFinite := by
  suffices ∀ {V W : SmoothRep.{w} A G}, (V ≅ W) → V.IsZFinite → W.IsZFinite from
    ⟨this e, this e.symm⟩
  intro V W e hV
  have h : ∀ y, e.hom.hom.hom (e.inv.hom.hom y) = y := fun y ↦ congr($(e.inv_hom_id).hom.hom y)
  have hf : Function.Surjective e.hom.hom.hom := Function.RightInverse.surjective h
  have hker := centerActionHom_eq_zero_of_surjective e.hom hf
  have := hV.finiteType
  refine ⟨Algebra.FiniteType.of_surjective (centerImageMap hker) (centerImageMap_surjective hker),
    fun K hK ↦ ?_⟩
  have := hV.finite_invariants K hK
  exact finite_centerInvariants_of_surjective e.hom hf K fun y hy ↦
    ⟨e.inv.hom.hom y, hom_mem_centerInvariants e.inv hy, h y⟩

/-- An admissible representation whose image `Z_V` of the smooth centre is of finite type is
Z-finite. -/
theorem isZFinite_of_isAdmissible (V : SmoothRep.{w} A G) [V.obj.ρ.IsAdmissible]
    [Algebra.FiniteType A V.centerImage] : V.IsZFinite := by
  refine ⟨‹_›, fun K hK ↦ ?_⟩
  have := Representation.IsAdmissible.finite_invariants (ρ := V.obj.ρ) K hK
  have h : (V.centerInvariants K).restrictScalars A =
      Representation.invariants (V.obj.ρ.comp (K : Subgroup G).subtype) :=
    Submodule.ext fun _ ↦ by rw [Submodule.restrictScalars_mem, mem_centerInvariants]
  have : Module.Finite A ((V.centerInvariants K).restrictScalars A) := by rwa [h]
  have : Module.Finite V.centerImage ((V.centerInvariants K).restrictScalars A) :=
    Module.Finite.of_restrictScalars_finite A _ _
  exact Module.Finite.equiv (Submodule.restrictScalarsEquiv A _ _ (V.centerInvariants K))

/-- A representation on the zero module is Z-finite. -/
theorem isZFinite_of_subsingleton (V : SmoothRep.{w} A G) [Subsingleton V.obj] : V.IsZFinite :=
  isZFinite_of_isAdmissible V

/-- On a trivial representation every vector is invariant. -/
@[simp]
theorem centerInvariants_eq_top (V : SmoothRep.{w} A G) [V.obj.ρ.IsTrivial] (U : Subgroup G) :
    V.centerInvariants U = ⊤ :=
  Submodule.ext fun x ↦ by
    rw [mem_centerInvariants, Representation.invariants_eq_top]
    simp

/-- A trivial representation of a group with a compact open subgroup is Z-finite exactly when it is
a finitely generated `A`-module. -/
theorem isZFinite_iff_finite_of_isTrivial [SeparatelyContinuousMul G]
    (V : SmoothRep.{max u v} A G) [V.obj.ρ.IsTrivial]
    (hG : ∃ K : OpenSubgroup G, IsCompact (K : Set G)) :
    V.IsZFinite ↔ Module.Finite A V.obj := by
  have hsurj : Function.Surjective (algebraMap A V.centerImage) := fun a ↦ by
    obtain ⟨z, hz⟩ := mem_centerImage.1 a.property
    refine ⟨SmoothCenter.scalar z, Subtype.ext (LinearMap.ext fun x ↦ ?_)⟩
    rw [Subalgebra.coe_algebraMap, Module.algebraMap_end_apply, ← hz, centerActionHom_apply,
      SmoothCenter.app_apply_of_forall_eq z V fun g ↦ V.obj.ρ.isTrivial_apply g x]
  have : Module.Finite A V.centerImage :=
    Module.Finite.of_surjective (Algebra.linearMap A V.centerImage) hsurj
  constructor
  · intro h
    obtain ⟨K, hK⟩ := hG
    have := h.finite_invariants K hK
    rw [centerInvariants_eq_top] at this
    have : Module.Finite V.centerImage V.obj := Module.Finite.equiv Submodule.topEquiv
    exact Module.Finite.trans V.centerImage V.obj
  · intro _
    exact isZFinite_of_isAdmissible V

/-- The countable direct sum of trivial `ℚ`-lines of the trivial group is not Z-finite. -/
example : ¬ (of (Representation.trivial ℚ PUnit.{1} (ℕ →₀ ℚ))).IsZFinite := fun h ↦ by
  have : (of (Representation.trivial ℚ PUnit.{1} (ℕ →₀ ℚ))).obj.ρ.IsTrivial :=
    inferInstanceAs (Representation.trivial ℚ PUnit.{1} (ℕ →₀ ℚ)).IsTrivial
  have : Module.Finite ℚ (ℕ →₀ ℚ) :=
    (isZFinite_iff_finite_of_isTrivial _ ⟨⊤, (Set.toFinite _).isCompact⟩).1 h
  exact (Module.finite_finsupp_self_iff.1 this).elim (not_subsingleton ℚ)
    (not_finite_iff_infinite.2 inferInstance)

end SmoothRep

end TauCeti
