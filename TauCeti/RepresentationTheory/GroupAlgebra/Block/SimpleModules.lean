/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Lift
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Principal
public import TauCeti.RepresentationTheory.Simple.Basic
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Simple.OfModule
import TauCeti.RingTheory.Idempotents.Jacobson
import TauCeti.RingTheory.Idempotents.Module
import TauCeti.RingTheory.KrullSchmidt.Indecomposable

/-!
# The simple modules of a block

Let `O` be a commutative ring, `k` a field that is an `O`-algebra and `G` a group. For an element
`b` of the group algebra `O[G]`, `TauCeti.blockSimpleClasses k b` is the set of isomorphism classes
of simple finite-dimensional representations of `G` over `k` on which the image of `b` in `k[G]`
acts as the identity. For a block idempotent `e_B` of `k[G]`, with `O = k`, or of `O[G]`, with `O`
a complete discrete valuation ring and `k` its residue field, this is the set `IBr(B)` of the simple
modules of the block `B`.

For `G` finite, the sets `IBr(B)`, for `B` running over the blocks of `k[G]`, are nonempty and
partition the isomorphism classes of simple modules. A simple module is indecomposable, so exactly
one member of a complete orthogonal family of block idempotents acts on it as the identity. A block
idempotent is not in the Jacobson radical, so it acts nontrivially, hence as the identity, on some
simple module. The field `k` may have any characteristic and need not split `G`.

If `O` is Henselian along the kernel of a surjection `O → k`, the blocks of `O[G]` correspond to
those of `k[G]` by reduction, and corresponding blocks have the same simple modules. So the sets
`IBr(B)`, for `B` running over the blocks of `O[G]`, form the same partition.

## Main definitions

* `TauCeti.blockSimpleClasses k b`: the isomorphism classes of simple representations of `G` over
  `k` on which `b ∈ O[G]` acts as the identity.

## Main results

* `TauCeti.mk_mem_blockSimpleClasses_iff`: membership of the class of a simple representation.
* `TauCeti.asAlgebraHom_ne_zero_of_mk_mem_blockSimpleClasses`: a central element does not act as
  zero on its simple modules.
* `TauCeti.blockSimpleClasses_nonempty`: every nonzero central idempotent of `k[G]`, in particular
  every block idempotent, has a simple module.
* `TauCeti.existsUnique_isBlockIdempotent_mem_blockSimpleClasses`: every simple module lies in
  exactly one block of `k[G]`, so the sets of simple modules of the blocks partition the isomorphism
  classes of simple modules.
* `TauCeti.injOn_blockSimpleClasses`: a block of `k[G]` is determined by its simple modules.
* `TauCeti.blockSimpleClasses_centerMapRingHom`: a central element of `O[G]` and its reduction to
  `k[G]` have the same simple modules.
* `TauCeti.blockSimpleClasses_nonempty_of_henselianRing`,
  `TauCeti.existsUnique_isBlockIdempotent_mem_blockSimpleClasses_of_henselianRing` and
  `TauCeti.injOn_blockSimpleClasses_of_henselianRing`: the same for the blocks of `O[G]`.
* `TauCeti.mk_mem_blockSimpleClasses_principalBlockIdempotent`: the trivial module lies in the
  principal block.
* `TauCeti.mk_mem_blockSimpleClasses_domCongr_iff`: transport along an isomorphism of groups.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, §12.1, p. 227.
-/

public section

open CategoryTheory MonoidAlgebra
open scoped MonoidAlgebra

namespace TauCeti

universe u v

/-! ### The simple modules of an element of the group algebra -/

section Defs

variable {O : Type*} {G : Type v} [CommSemiring O] [Monoid G] (k : Type u) [Field k] [Algebra O k]

/-- The **simple modules of a block**: for `b ∈ O[G]`, the isomorphism classes of simple
finite-dimensional representations of `G` over `k` on which the image of `b` in `k[G]` acts as the
identity. For a block idempotent `e_B` of `k[G]`, or of `O[G]` with residue field `k`, this is the
set `IBr(B)`. -/
def blockSimpleClasses (b : O[G]) : Set (SimpleFDRepClasses k G) :=
  {c | ∃ (X : FDRep k G) (_ : Simple X), SimpleFDRepClasses.mk X = c ∧
    Representation.asAlgebraHom X.ρ (mapRingHom G (algebraMap O k) b) = 1}

variable {k} {b : O[G]}

/-- **Membership does not depend on the representative.** The class of a simple representation `X`
belongs to `b` exactly when `b` acts on `X` as the identity. -/
@[simp]
theorem mk_mem_blockSimpleClasses_iff (X : FDRep k G) [Simple X] :
    SimpleFDRepClasses.mk X ∈ blockSimpleClasses k b ↔
      Representation.asAlgebraHom X.ρ (mapRingHom G (algebraMap O k) b) = 1 := by
  refine ⟨fun ⟨Y, _, h, hb⟩ ↦ ?_, fun h ↦ ⟨X, inferInstance, rfl, h⟩⟩
  obtain ⟨i⟩ := (SimpleFDRepClasses.mk_eq_mk_iff Y X).mp h
  rw [← (FDRep.isoToEquiv i).conjAlgEquiv_asAlgebraHom, hb, map_one]

variable (O G k) in
/-- Every simple module belongs to `1`. -/
@[simp]
theorem blockSimpleClasses_one : blockSimpleClasses k (1 : O[G]) = Set.univ := by
  refine Set.eq_univ_of_forall fun c ↦ ?_
  induction c using SimpleFDRepClasses.ind with
  | h X hX => simp

variable (O G k) in
/-- No simple module belongs to `0`. -/
@[simp]
theorem blockSimpleClasses_zero : blockSimpleClasses k (0 : O[G]) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun c ↦ ?_
  induction c using SimpleFDRepClasses.ind with
  | h X hX =>
    have := (FDRep.isIrreducible_of_simple X).nontrivial
    simp

/-- The simple modules of `b ∈ O[G]` are those of its image in `k[G]`. -/
@[simp]
theorem blockSimpleClasses_mapRingHom (b : O[G]) :
    blockSimpleClasses k (mapRingHom G (algebraMap O k) b) = blockSimpleClasses k b := by
  ext c
  induction c using SimpleFDRepClasses.ind with
  | h X hX => simp

/-- **A central element and its image in `k[G]` have the same simple modules**, for instance a block
idempotent of `O[G]` and its reduction to the residue field. -/
theorem blockSimpleClasses_centerMapRingHom (b : Subalgebra.center O O[G]) :
    blockSimpleClasses k (centerMapRingHom G (algebraMap O k) b : k[G]) =
      blockSimpleClasses k (b : O[G]) := by
  rw [coe_centerMapRingHom, blockSimpleClasses_mapRingHom]

/-- A central element of `O[G]` does not act as zero on its simple modules, since it acts on them as
the identity. -/
theorem asAlgebraHom_ne_zero_of_mk_mem_blockSimpleClasses {b : Subalgebra.center O O[G]}
    {X : FDRep k G} [Simple X] (h : SimpleFDRepClasses.mk X ∈ blockSimpleClasses k (b : O[G])) :
    Representation.asAlgebraHom X.ρ (centerMapRingHom G (algebraMap O k) b) ≠ 0 := by
  have := (FDRep.isIrreducible_of_simple X).nontrivial
  rw [coe_centerMapRingHom, (mk_mem_blockSimpleClasses_iff X).1 h]
  exact one_ne_zero

/-- **Transport along an isomorphism of groups.** A simple representation `X` of `G'` belongs to the
image of `b` along `σ : G ≃* G'` exactly when `b` acts as the identity on the representation of `G`
obtained from `X` along `σ`. -/
theorem mk_mem_blockSimpleClasses_domCongr_iff {G' : Type*} [Monoid G'] (σ : G ≃* G')
    (X : FDRep k G') [Simple X] :
    SimpleFDRepClasses.mk X ∈ blockSimpleClasses k (domCongr O O σ b) ↔
      Representation.asAlgebraHom (X.ρ.comp σ.toMonoidHom)
        (mapRingHom G (algebraMap O k) b) = 1 := by
  have hmap : mapRingHom G' (algebraMap O k) (domCongr O O σ b) =
      domCongr k k σ (mapRingHom G (algebraMap O k) b) := by
    ext g
    simp
  rw [mk_mem_blockSimpleClasses_iff, hmap, Representation.asAlgebraHom_domCongr]

end Defs

/-! ### The partition by the blocks of `k[G]` -/

section Field

variable {k : Type u} {G : Type v} [Field k] [Monoid G] {b b' : Subalgebra.center k k[G]}

/-- The class of a simple representation `X` belongs to `b ∈ k[G]` exactly when `b` fixes every
element of the `k[G]`-module of `X`. -/
theorem mk_mem_blockSimpleClasses_iff_forall_smul_eq_self {b : k[G]} (X : FDRep k G) [Simple X] :
    SimpleFDRepClasses.mk X ∈ blockSimpleClasses k b ↔
      ∀ m : Representation.asModule X.ρ, b • m = m := by
  rw [mk_mem_blockSimpleClasses_iff, Algebra.algebraMap_self, mapRingHom_id, RingHom.id_apply,
    Representation.asAlgebraHom_eq_one_iff_forall_smul_eq_self]

/-- **Distinct blocks have no simple module in common.** -/
theorem IsBlockIdempotent.disjoint_blockSimpleClasses (hb : IsBlockIdempotent b)
    (hb' : IsBlockIdempotent b') (hne : b ≠ b') :
    Disjoint (blockSimpleClasses k (b : k[G])) (blockSimpleClasses k (b' : k[G])) := by
  refine Set.disjoint_left.mpr fun c ↦ ?_
  induction c using SimpleFDRepClasses.ind with
  | h X hX =>
    rw [mk_mem_blockSimpleClasses_iff_forall_smul_eq_self,
      mk_mem_blockSimpleClasses_iff_forall_smul_eq_self]
    refine fun h h' ↦ hne (hb.eq_of_commute_of_mul_ne_zero hb' (Commute.all _ _) fun h0 ↦ ?_)
    -- `b b' = 0` acts on `X` as the identity.
    have := IsSimpleModule.nontrivial k[G] (Representation.asModule X.ρ)
    obtain ⟨m, hm⟩ := exists_ne (0 : Representation.asModule X.ρ)
    refine hm ?_
    rw [← h m, ← h' m, smul_smul, ← Subalgebra.coe_mul, h0, ZeroMemClass.coe_zero, zero_smul]

variable [Finite G]

/-- **Every block has a simple module.** Every nonzero central idempotent of `k[G]`, in particular
every block idempotent, acts as the identity on some simple module. -/
theorem blockSimpleClasses_nonempty (hb : IsIdempotentElem b) (h0 : b ≠ 0) :
    (blockSimpleClasses k (b : k[G])).Nonempty := by
  obtain ⟨I, hI, hbI⟩ := (hb.map (Subalgebra.center k k[G]).val).exists_isCoatom_forall_smul_eq_self
    (fun x ↦ (Subalgebra.mem_center_iff.1 b.property x).symm) (by simpa using h0)
  have : IsSimpleModule k[G] (k[G] ⧸ I) := isSimpleModule_iff_isCoatom.2 hI
  have : Module.Finite k (k[G] ⧸ I) := Module.Finite.trans k[G] _
  obtain ⟨X, _, ⟨e⟩⟩ :=
    FDRep.exists_simple_nonempty_asModule_linearEquiv (k := k) (G := G) (k[G] ⧸ I)
  refine ⟨.mk X, (mk_mem_blockSimpleClasses_iff_forall_smul_eq_self X).mpr fun m ↦
    e.injective ?_⟩
  rw [map_smul]
  exact hbI (e m)

/-- **Every simple module lies in exactly one block** of `k[G]`. -/
theorem existsUnique_isBlockIdempotent_mem_blockSimpleClasses (c : SimpleFDRepClasses k G) :
    ∃! b : Subalgebra.center k k[G],
      IsBlockIdempotent b ∧ c ∈ blockSimpleClasses k (b : k[G]) := by
  obtain ⟨n, e, he, hep⟩ := exists_completeOrthogonalIdempotents_isBlockIdempotent k G
  obtain ⟨i, hi⟩ : ∃ i, c ∈ blockSimpleClasses k (e i : k[G]) := by
    induction c using SimpleFDRepClasses.ind with
    | h X hX =>
      simp only [mk_mem_blockSimpleClasses_iff_forall_smul_eq_self]
      exact ((IsSimpleModule.isIndecomposableModule (A := k[G])
        (M := Representation.asModule X.ρ)).existsUnique_forall_smul_eq_self
          (he.map (Subalgebra.center k k[G]).val.toRingHom) fun i ↦ (e i).property).exists
  exact ⟨e i, ⟨hep i, hi⟩, fun b hb ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hb.1.disjoint_blockSimpleClasses (hep i) hne) hb.2 hi⟩

/-- **A block is determined by its simple modules.** -/
theorem injOn_blockSimpleClasses :
    Set.InjOn (fun b : Subalgebra.center k k[G] ↦ blockSimpleClasses k (b : k[G]))
      {b | IsBlockIdempotent b} := by
  intro b hb b' hb' h
  obtain ⟨c, hc⟩ := blockSimpleClasses_nonempty hb.isIdempotentElem hb.ne_zero
  have hc' : c ∈ blockSimpleClasses k (b' : k[G]) := Eq.subset h hc
  exact (existsUnique_isBlockIdempotent_mem_blockSimpleClasses c).unique ⟨hb, hc⟩ ⟨hb', hc'⟩

/-- **The trivial module lies in the principal block.** A representation equivalent to the trivial
one belongs to the principal block idempotent of `k[G]`. -/
theorem mk_mem_blockSimpleClasses_principalBlockIdempotent (X : FDRep k G) [Simple X]
    (e : Representation.Equiv X.ρ (Representation.trivial k G k)) :
    SimpleFDRepClasses.mk X ∈ blockSimpleClasses k (principalBlockIdempotent k G : k[G]) := by
  rw [mk_mem_blockSimpleClasses_iff, Algebra.algebraMap_self, mapRingHom_id, RingHom.id_apply,
    ← map_eq_one_iff _ (e.toLinearEquiv.conjAlgEquiv k).injective, e.conjAlgEquiv_asAlgebraHom,
    asAlgebraHom_trivial_principalBlockIdempotent]

end Field

/-! ### The partition by the blocks of `O[G]` -/

section Lift

variable {O : Type*} {k : Type u} {G : Type v} [CommRing O] [Field k] [Algebra O k] [Group G]
  [Finite G] {I : Ideal O} [HenselianRing O I]

/-- **Every block of `O[G]` has a simple module** over `k`, for `O` Henselian along the kernel of a
surjection `O → k` onto a field, for instance a complete discrete valuation ring with residue
field `k`. -/
theorem blockSimpleClasses_nonempty_of_henselianRing (hπ : Function.Surjective (algebraMap O k))
    (hker : RingHom.ker (algebraMap O k) = I) {b : Subalgebra.center O O[G]}
    (hb : IsBlockIdempotent b) : (blockSimpleClasses k (b : O[G])).Nonempty := by
  have hb' := (bijOn_centerMapRingHom_isBlockIdempotent (G := G) I hπ hker).mapsTo hb
  rw [← blockSimpleClasses_centerMapRingHom]
  exact blockSimpleClasses_nonempty hb'.isIdempotentElem hb'.ne_zero

/-- **Every simple `k[G]`-module lies in exactly one block of `O[G]`**, for `O` Henselian along the
kernel of a surjection `O → k` onto a field. By `TauCeti.blockSimpleClasses_centerMapRingHom` the
resulting partition is the one by the blocks of `k[G]`, with each block of `k[G]` replaced by its
lift. -/
theorem existsUnique_isBlockIdempotent_mem_blockSimpleClasses_of_henselianRing
    (hπ : Function.Surjective (algebraMap O k)) (hker : RingHom.ker (algebraMap O k) = I)
    (c : SimpleFDRepClasses k G) :
    ∃! b : Subalgebra.center O O[G],
      IsBlockIdempotent b ∧ c ∈ blockSimpleClasses k (b : O[G]) := by
  have hbij := bijOn_centerMapRingHom_isBlockIdempotent (G := G) I hπ hker
  obtain ⟨b₀, ⟨hb₀, hc⟩, huniq⟩ := existsUnique_isBlockIdempotent_mem_blockSimpleClasses c
  obtain ⟨b, hb, rfl⟩ := hbij.surjOn hb₀
  rw [blockSimpleClasses_centerMapRingHom] at hc
  refine ⟨b, ⟨hb, hc⟩, fun b' hb' ↦ hbij.injOn hb'.1 hb (huniq _ ⟨hbij.mapsTo hb'.1, ?_⟩)⟩
  rw [blockSimpleClasses_centerMapRingHom]
  exact hb'.2

/-- **A block of `O[G]` is determined by its simple modules** over `k`, for `O` Henselian along the
kernel of a surjection `O → k` onto a field. -/
theorem injOn_blockSimpleClasses_of_henselianRing (hπ : Function.Surjective (algebraMap O k))
    (hker : RingHom.ker (algebraMap O k) = I) :
    Set.InjOn (fun b : Subalgebra.center O O[G] ↦ blockSimpleClasses k (b : O[G]))
      {b | IsBlockIdempotent b} := by
  have hbij := bijOn_centerMapRingHom_isBlockIdempotent (G := G) I hπ hker
  simpa only [Function.comp_def, blockSimpleClasses_centerMapRingHom] using
    (injOn_blockSimpleClasses (k := k) (G := G)).comp hbij.injOn hbij.mapsTo

end Lift

end TauCeti
