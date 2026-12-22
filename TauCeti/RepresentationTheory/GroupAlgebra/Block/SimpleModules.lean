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
import TauCeti.RepresentationTheory.OfModule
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
* `TauCeti.blockSimpleClasses_nonempty`: every nonzero central idempotent of `k[G]`, in particular
  every block idempotent, has a simple module.
* `TauCeti.blockSimpleClasses_partition`: the sets of simple modules of the blocks of `k[G]` are
  nonempty and partition the isomorphism classes of simple modules.
* `TauCeti.blockSimpleClasses_centerMapRingHom`: a central element of `O[G]` and its reduction to
  `k[G]` have the same simple modules.
* `TauCeti.blockSimpleClasses_partition_of_henselianRing`: the partition by the blocks of `O[G]`.
* `TauCeti.mem_blockSimpleClasses_principalBlockIdempotent`: the trivial module lies in the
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
theorem blockSimpleClasses_mapRingHom (b : O[G]) :
    blockSimpleClasses k (mapRingHom G (algebraMap O k) b) = blockSimpleClasses k b := by
  ext c
  induction c using SimpleFDRepClasses.ind with
  | h X hX => simp

/-- **A central element and its image in `k[G]` have the same simple modules**, for instance a block
idempotent of `O[G]` and its reduction to the residue field. -/
theorem blockSimpleClasses_centerMapRingHom {O G : Type*} [CommRing O] [Group G] [Algebra O k]
    (b : Subalgebra.center O O[G]) :
    blockSimpleClasses k (centerMapRingHom G (algebraMap O k) b : k[G]) =
      blockSimpleClasses k (b : O[G]) := by
  rw [coe_centerMapRingHom, blockSimpleClasses_mapRingHom]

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

variable {k : Type u} {G : Type v} [Field k] [Group G] {b b' : Subalgebra.center k k[G]}

/-- An element of `k[G]` acts on a representation as the identity exactly when it fixes every
element of the corresponding `k[G]`-module. -/
private theorem asAlgebraHom_eq_one_iff_forall_smul_eq_self {V : Type*} [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) (x : k[G]) :
    ρ.asAlgebraHom x = 1 ↔ ∀ m : ρ.asModule, x • m = m := by
  refine ⟨fun h m ↦ ρ.asModuleEquiv.injective ?_, fun h ↦ LinearMap.ext fun v ↦ ?_⟩
  · rw [Representation.asModuleEquiv_map_smul, h, one_apply_eq_self]
  · obtain ⟨m, rfl⟩ := ρ.asModuleEquiv.surjective v
    rw [← Representation.asModuleEquiv_map_smul, h, one_apply_eq_self]

/-- The class of a simple representation `X` belongs to `b ∈ k[G]` exactly when `b` fixes every
element of the `k[G]`-module of `X`. -/
theorem mk_mem_blockSimpleClasses_iff_forall_smul_eq_self {b : k[G]} (X : FDRep k G) [Simple X] :
    SimpleFDRepClasses.mk X ∈ blockSimpleClasses k b ↔
      ∀ m : Representation.asModule X.ρ, b • m = m := by
  rw [mk_mem_blockSimpleClasses_iff, Algebra.algebraMap_self, mapRingHom_id, RingHom.id_apply,
    asAlgebraHom_eq_one_iff_forall_smul_eq_self]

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
  have hb' : IsIdempotentElem (b : k[G]) := hb.map (Subalgebra.center k k[G]).val
  -- A maximal left ideal `I` with `b ∉ I`.
  obtain ⟨I, hI, hbI⟩ : ∃ I : Submodule k[G] k[G], IsCoatom I ∧ (b : k[G]) ∉ I := by
    by_contra! h
    exact h0 (Subtype.ext (hb'.eq_zero_of_mem_jacobson (Submodule.mem_sInf.2 fun I hI ↦ h I hI)))
  let M := k[G] ⧸ I
  have : IsSimpleModule k[G] M := isSimpleModule_iff_isCoatom.2 hI
  -- The endomorphism `b` of `M` is idempotent and nonzero, hence the identity.
  let φ : Module.End k[G] M := .smulLeft (b : k[G]) b.property
  have hφ (m : M) : φ m = (b : k[G]) • m := Module.End.smulLeft_apply ..
  have hφi : IsIdempotentElem φ := LinearMap.ext fun m ↦ by
    rw [mul_apply_eq_comp, hφ, hφ, smul_smul, hb'.eq]
  have hφ1 : φ = 1 := by
    refine ((IsSimpleModule.isIndecomposableModule (A := k[G])
      (M := M)).eq_zero_or_eq_one_of_isIdempotentElem hφi).resolve_left fun h ↦ hbI ?_
    have := (hφ (Submodule.Quotient.mk 1)).symm.trans (by rw [h, LinearMap.zero_apply])
    rwa [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at this
  -- Carry `M` over to an object of `FDRep k G`.
  have : Module.Finite k M := Module.Finite.trans k[G] M
  let ρ := _root_.Representation.ofModule' (k := k) (G := G) M
  let X := FDRep.ofShrink ρ
  let e : _root_.Representation.asModule X.ρ ≃ₗ[k[G]] M :=
    (Representation.asModuleLinearEquivOfEquiv (FDRep.ofShrinkEquiv ρ)).trans
      (Representation.ofModule'AsModuleEquiv M)
  have : IsSimpleModule k[G] (_root_.Representation.asModule X.ρ) := .congr e
  have : Simple X := (FDRep.simple_iff_isIrreducible X).mpr
    ((_root_.Representation.irreducible_iff_isSimpleModule_asModule X.ρ).mpr inferInstance)
  refine ⟨.mk X, (mk_mem_blockSimpleClasses_iff_forall_smul_eq_self X).mpr fun m ↦
    e.injective ?_⟩
  rw [map_smul, ← hφ, hφ1, one_apply_eq_self]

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

variable (k G) in
/-- **The simple modules of the blocks partition the simple modules.** For a field `k` and a finite
group `G`, the set `IBr(B) = blockSimpleClasses k e_B` is nonempty for every block idempotent `e_B`
of `k[G]`, and every isomorphism class of simple `k[G]`-modules lies in `blockSimpleClasses k e_B`
for exactly one `e_B`. -/
theorem blockSimpleClasses_partition :
    (∀ b : Subalgebra.center k k[G], IsBlockIdempotent b →
        (blockSimpleClasses k (b : k[G])).Nonempty) ∧
      ∀ c : SimpleFDRepClasses k G, ∃! b : Subalgebra.center k k[G],
        IsBlockIdempotent b ∧ c ∈ blockSimpleClasses k (b : k[G]) :=
  ⟨fun _ hb ↦ blockSimpleClasses_nonempty hb.isIdempotentElem hb.ne_zero,
    existsUnique_isBlockIdempotent_mem_blockSimpleClasses⟩

/-- **A block is determined by its simple modules.** -/
theorem injOn_blockSimpleClasses :
    Set.InjOn (fun b : Subalgebra.center k k[G] ↦ blockSimpleClasses k (b : k[G]))
      {b | IsBlockIdempotent b} := by
  intro b hb b' hb' h
  obtain ⟨c, hc⟩ := (blockSimpleClasses_partition k G).1 b hb
  have hc' : c ∈ blockSimpleClasses k (b' : k[G]) := Eq.subset h hc
  exact (existsUnique_isBlockIdempotent_mem_blockSimpleClasses c).unique ⟨hb, hc⟩ ⟨hb', hc'⟩

/-- **The trivial module lies in the principal block.** A representation equivalent to the trivial
one belongs to the principal block idempotent of `k[G]`. -/
theorem mem_blockSimpleClasses_principalBlockIdempotent (X : FDRep k G) [Simple X]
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

/-- **The partition of the simple modules by the blocks of `O[G]`.** Let `O` be Henselian along the
kernel of a surjection `O → k` onto a field, for instance a complete discrete valuation ring with
residue field `k`. For every block idempotent `e_B` of `O[G]` the set `blockSimpleClasses k e_B` of
simple `k[G]`-modules is nonempty, and every isomorphism class of simple `k[G]`-modules lies in
`blockSimpleClasses k e_B` for exactly one `e_B`. By `TauCeti.blockSimpleClasses_centerMapRingHom`
this is the partition by the blocks of `k[G]`, with each block of `k[G]` replaced by its lift. -/
theorem blockSimpleClasses_partition_of_henselianRing
    (hπ : Function.Surjective (algebraMap O k)) (hker : RingHom.ker (algebraMap O k) = I) :
    (∀ b : Subalgebra.center O O[G], IsBlockIdempotent b →
        (blockSimpleClasses k (b : O[G])).Nonempty) ∧
      ∀ c : SimpleFDRepClasses k G, ∃! b : Subalgebra.center O O[G],
        IsBlockIdempotent b ∧ c ∈ blockSimpleClasses k (b : O[G]) := by
  have hbij := bijOn_centerMapRingHom_isBlockIdempotent (G := G) I hπ hker
  refine ⟨fun b hb ↦ ?_, fun c ↦ ?_⟩
  · rw [← blockSimpleClasses_centerMapRingHom]
    exact (blockSimpleClasses_partition k G).1 _ (hbij.mapsTo hb)
  · obtain ⟨b₀, ⟨hb₀, hc⟩, huniq⟩ := existsUnique_isBlockIdempotent_mem_blockSimpleClasses c
    obtain ⟨b, hb, rfl⟩ := hbij.surjOn hb₀
    rw [blockSimpleClasses_centerMapRingHom] at hc
    refine ⟨b, ⟨hb, hc⟩, fun b' hb' ↦ hbij.injOn hb'.1 hb (huniq _ ⟨hbij.mapsTo hb'.1, ?_⟩)⟩
    rw [blockSimpleClasses_centerMapRingHom]
    exact hb'.2

end Lift

end TauCeti
