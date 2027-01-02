/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.SimpleModules
public import TauCeti.RingTheory.CompositionSeries.Multiplicity.Basic
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RingTheory.CompositionSeries.Annihilator
import TauCeti.RingTheory.Idempotents.Module
import TauCeti.RingTheory.Idempotents.Primitive.Decomposition

/-!
# The block of an indecomposable module

Let `O` be a domain, `A` a commutative `O`-algebra and `G` a finite group. A block idempotent `b`
of `O[G]`, read in `A[G]`, is a central idempotent, so it acts on an indecomposable `A[G]`-module
`M` as `0` or as the identity. Exactly one block idempotent acts as the identity; it is **the
block** of `M`, `TauCeti.IsIndecomposableModule.block`.

In a `p`-modular system `(K, O, k)` this applies to the indecomposable `O[G]`-lattices, with
`A = O`, to the irreducible `K[G]`-modules and to the simple and the indecomposable projective
`k[G]`-modules. It defines the maps `Irr(G) → Bl(G)` and `IBr(G) → Bl(G)` whose fibres are the
sets `Irr(B)` (`TauCeti.blockCharacters`) and `IBr(B)` (`TauCeti.blockSimpleClasses`). They are
surjective, by `TauCeti.blockCharacters_nonempty` and
`TauCeti.blockSimpleClasses_nonempty_of_henselianRing`.

Modules related by a nonzero homomorphism lie in the same block, as do a module and its composition
factors, and a lattice and its indecomposable scalar extensions (a lattice with an indecomposable
scalar extension is itself indecomposable, by
`Representation.isIndecomposableModule_asModule_of_baseChange`).

The ring `O` is a domain so that `O[G]` embeds in the group algebra over the fraction field, whose
centre is Artinian; this gives the existence of a block idempotent acting as the identity. No
completeness is needed, and `M` need not be finitely generated.

## Main definitions

* `TauCeti.IsIndecomposableModule.block`: the block idempotent of `O[G]` that acts on `M` as the
  identity.
* `TauCeti.IsSimpleModule.block`: the case of a simple module.

## Main results

* `TauCeti.IsIndecomposableModule.block_eq_iff`: the block of `M` is the only block idempotent that
  acts as the identity, and `TauCeti.IsIndecomposableModule.block_ne_iff`: the others act as `0`.
* `TauCeti.IsIndecomposableModule.block_eq_of_ne_zero`: a nonzero homomorphism joins modules of the
  same block.
* `TauCeti.IsIndecomposableModule.block_eq_of_jordanHolderMultiplicity_ne_zero`: the composition
  factors of `M` lie in the block of `M`.
* `TauCeti.IsIndecomposableModule.block_baseChange`: scalar extension preserves the block.
* `TauCeti.IsIndecomposableModule.mk_mem_blockSimpleClasses_iff`: the fibres on the simple modules
  are the `IBr(B)`. The analogue for `Irr(B)` is
  `TauCeti.IsIndecomposableModule.character_mem_blockCharacters_iff`, in
  `TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Corollary 12.1.3, p. 228, and §12.2,
  pp. 231–232.
* J. M. Martínez, *Modular representation theory of finite groups*, Definition 2.1, p. 9, and
  Theorems 2.11–2.12, p. 15.
-/

public section

open CategoryTheory MonoidAlgebra
open scoped MonoidAlgebra

namespace TauCeti

namespace IsIndecomposableModule

variable {O A G M N : Type*} [CommRing O] [CommRing A] [Algebra O A] [Monoid G]
  [AddCommGroup M] [Module A[G] M] [AddCommGroup N] [Module A[G] N]

/-- **An indecomposable module lies in exactly one block.** Let `O` be a domain, `A` a commutative
`O`-algebra and `G` finite. Exactly one block idempotent of `O[G]` acts as the identity on a given
indecomposable `A[G]`-module. -/
theorem existsUnique_isBlockIdempotent_forall_smul_eq_self (O : Type*) [CommRing O] [IsDomain O]
    [Algebra O A] [Finite G] (hM : IsIndecomposableModule A[G] M) :
    ∃! b : Subalgebra.center O O[G], IsBlockIdempotent b ∧
      ∀ m : M, mapRingHom G (algebraMap O A) (b : O[G]) • m = m := by
  -- The centre of `O[G]` embeds in that of `K[G]`, which is Artinian, for `K` the fraction field.
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type _) (_ : Field K) (_ : Algebra O K), FaithfulSMul O K :=
    ⟨FractionRing O, inferInstance, inferInstance, inferInstance⟩
  have := hM.nontrivial
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  have : Nontrivial (AddMonoid.End M) := ⟨0, 1, fun h ↦ hm₀ (DFunLike.congr_fun h m₀).symm⟩
  let F : Subalgebra.center O O[G] →+* Subalgebra.center K K[G] :=
    centerMapRingHom G (algebraMap O K)
  have hF : Function.Injective F :=
    centerMapRingHom_injective G (FaithfulSMul.algebraMap_injective O K)
  let act : Subalgebra.center O O[G] →+* AddMonoid.End M :=
    (Module.toAddMonoidEnd A[G] M).comp <|
      (mapRingHom G (algebraMap O A)).comp (Subalgebra.center O O[G]).val.toRingHom
  have hact (b : Subalgebra.center O O[G]) (m : M) :
      act b m = mapRingHom G (algebraMap O A) (b : O[G]) • m := rfl
  have h01 (b : Subalgebra.center O O[G]) (hb : IsIdempotentElem b) : act b = 0 ∨ act b = 1 :=
    (hM.forall_smul_eq_zero_or_forall_smul_eq_self
      (mapRingHom_mem_center G (algebraMap O A) b.property)
      ((hb.map (Subalgebra.center O O[G]).val).map (mapRingHom G (algebraMap O A)))).imp
      (fun h ↦ AddMonoidHom.ext h) fun h ↦ AddMonoidHom.ext h
  have := isArtinianRing_center_monoidAlgebra (R := K) (G := G)
  obtain ⟨e, he, he1⟩ := exists_isPrimitiveIdempotent_map_eq_one hF act h01
  refine ⟨e, ⟨he, fun m ↦ by rw [← hact, he1, AddMonoid.End.one_apply]⟩, fun b hb ↦
    hb.1.eq_of_commute_of_mul_ne_zero he (Commute.all _ _) fun h0 ↦ hm₀ ?_⟩
  have h1 : act (b * e) m₀ = m₀ := by
    rw [map_mul, he1, mul_one, hact, hb.2]
  rw [← h1, h0, map_zero, AddMonoid.End.zero_apply]

section Block

variable [IsDomain O] [Finite G]

variable (O) in
/-- **The block of an indecomposable module**: the unique block idempotent of `O[G]` that acts on
the indecomposable `A[G]`-module `M` as the identity. For the residue field `A = k` or the fraction
field `A = K` of a complete discrete valuation ring `O` this is the block of a modular or of an
ordinary representation, and for `A = O` the block of a lattice. -/
noncomputable def block (hM : IsIndecomposableModule A[G] M) :
    {b : Subalgebra.center O O[G] // IsBlockIdempotent b} :=
  ⟨(hM.existsUnique_isBlockIdempotent_forall_smul_eq_self O).choose,
    (hM.existsUnique_isBlockIdempotent_forall_smul_eq_self O).choose_spec.1.1⟩

variable (hM : IsIndecomposableModule A[G] M) (hN : IsIndecomposableModule A[G] N)
  {b : {b : Subalgebra.center O O[G] // IsBlockIdempotent b}}

/-- The block of `M` acts on `M` as the identity. -/
@[simp]
theorem block_smul (m : M) :
    mapRingHom G (algebraMap O A) ((hM.block O).val : O[G]) • m = m :=
  (hM.existsUnique_isBlockIdempotent_forall_smul_eq_self O).choose_spec.1.2 m

/-- The block of `M` is the only block idempotent that acts on `M` as the identity. -/
theorem block_eq_iff :
    hM.block O = b ↔ ∀ m : M, mapRingHom G (algebraMap O A) (b.val : O[G]) • m = m := by
  refine ⟨fun h ↦ h ▸ hM.block_smul, fun h ↦ Subtype.ext ?_⟩
  exact (hM.existsUnique_isBlockIdempotent_forall_smul_eq_self O).unique
    ⟨(hM.block O).property, hM.block_smul⟩ ⟨b.property, h⟩

/-- A block idempotent other than the block of `M` acts on `M` as `0`, and only such a one does. -/
theorem block_ne_iff :
    hM.block O ≠ b ↔ ∀ m : M, mapRingHom G (algebraMap O A) (b.val : O[G]) • m = 0 := by
  rw [Ne, block_eq_iff]
  refine ⟨((hM.forall_smul_eq_zero_or_forall_smul_eq_self
    (mapRingHom_mem_center G (algebraMap O A) b.val.property)
    (b.property.isIdempotentElem_val.map _)).resolve_right ·), fun h h1 ↦ ?_⟩
  have := hM.nontrivial
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact hm ((h1 m).symm.trans (h m))

include hM hN in
/-- **A nonzero homomorphism joins modules of the same block.** In particular isomorphic modules
have the same block, and so do a module and its indecomposable quotients. -/
theorem block_eq_of_ne_zero {f : M →ₗ[A[G]] N} (hf : f ≠ 0) : hM.block O = hN.block O := by
  by_contra h
  refine hf (LinearMap.ext fun m ↦ ?_)
  rw [← hM.block_smul (O := O) m, map_smul, hN.block_ne_iff.1 (Ne.symm h), LinearMap.zero_apply]

/-- **The composition factors of an indecomposable module lie in its block.** -/
theorem block_eq_of_jordanHolderMultiplicity_ne_zero [IsNoetherian A[G] M] [IsArtinian A[G] M]
    (h : jordanHolderMultiplicity A[G] M N ≠ 0) : hM.block O = hN.block O :=
  (hN.block_eq_iff.2
    (smul_eq_self_of_jordanHolderMultiplicity_ne_zero h hM.block_smul)).symm

end Block

section Representation

variable [IsDomain O] [Finite G] {b : {b : Subalgebra.center O O[G] // IsBlockIdempotent b}}

/-- The block of a representation of `G` over `A` is the block idempotent of `O[G]` that acts on it
as the identity operator. -/
theorem block_eq_iff_asAlgebraHom_eq_one {V : Type*} [AddCommGroup V] [Module A V]
    {ρ : Representation A G V} (hρ : IsIndecomposableModule A[G] ρ.asModule) :
    hρ.block O = b ↔ ρ.asAlgebraHom (mapRingHom G (algebraMap O A) (b.val : O[G])) = 1 := by
  rw [block_eq_iff, ρ.asAlgebraHom_eq_one_iff_forall_smul_eq_self]

/-- The block of a representation acts on it as the identity operator. -/
@[simp]
theorem asAlgebraHom_block {V : Type*} [AddCommGroup V] [Module A V] {ρ : Representation A G V}
    (hρ : IsIndecomposableModule A[G] ρ.asModule) :
    ρ.asAlgebraHom (mapRingHom G (algebraMap O A) ((hρ.block O).val : O[G])) = 1 :=
  hρ.block_eq_iff_asAlgebraHom_eq_one.1 rfl

/-- The block of a representation over `O` acts on it as the identity operator. This is
`asAlgebraHom_block` for `A = O`, without the identity map `O[G] → O[G]`. -/
@[simp]
theorem asAlgebraHom_block_self {L : Type*} [AddCommGroup L] [Module O L]
    {ρ : Representation O G L} (hρ : IsIndecomposableModule O[G] ρ.asModule) :
    ρ.asAlgebraHom ((hρ.block O).val : O[G]) = 1 := by
  simpa only [Algebra.algebraMap_self, mapRingHom_id, RingHom.id_apply] using
    hρ.asAlgebraHom_block (O := O)

/-- The block of a representation over `O` acts as the identity on every scalar extension, which
need not be indecomposable. -/
@[simp]
theorem block_smul_baseChange {L : Type*} [AddCommGroup L] [Module O L] {ρ : Representation O G L}
    (hρ : IsIndecomposableModule O[G] ρ.asModule) (m : (ρ.baseChange A).asModule) :
    mapRingHom G (algebraMap O A) ((hρ.block O).val : O[G]) • m = m := by
  refine (Representation.asAlgebraHom_eq_one_iff_forall_smul_eq_self _).1 ?_ m
  rw [Representation.asAlgebraHom_baseChange_mapRingHom, hρ.asAlgebraHom_block_self]
  exact LinearMap.baseChange_id

/-- **Scalar extension preserves the block.** If a representation over `O` and its scalar extension
to `A` are both indecomposable, they lie in the same block of `O[G]`. -/
theorem block_baseChange {L : Type*} [AddCommGroup L] [Module O L] {ρ : Representation O G L}
    (hρ : IsIndecomposableModule O[G] ρ.asModule)
    (hρA : IsIndecomposableModule A[G] (ρ.baseChange A).asModule) :
    block (M := (ρ.baseChange A).asModule) O hρA = hρ.block O :=
  (block_eq_iff (M := (ρ.baseChange A).asModule) hρA).2 hρ.block_smul_baseChange

end Representation

/-! ### The simple modules of a block -/

/-- **`IBr(B)` is the fibre over `B`** of the map sending a simple module over `k` to its block. -/
theorem mk_mem_blockSimpleClasses_iff [IsDomain O] [Finite G] {k : Type*} [Field k] [Algebra O k]
    {X : FDRep k G} [Simple X] (hX : IsIndecomposableModule k[G] (Representation.asModule X.ρ))
    {b : {b : Subalgebra.center O O[G] // IsBlockIdempotent b}} :
    SimpleFDRepClasses.mk X ∈ blockSimpleClasses k (b.val : O[G]) ↔ hX.block O = b := by
  rw [TauCeti.mk_mem_blockSimpleClasses_iff, block_eq_iff_asAlgebraHom_eq_one]

end IsIndecomposableModule

variable (O A G S : Type*) [CommRing O] [IsDomain O] [CommRing A] [Algebra O A] [Monoid G]
  [Finite G] [AddCommGroup S] [Module A[G] S] [IsSimpleModule A[G] S] in
/-- **The block of a simple module**: its block as an indecomposable module. -/
noncomputable abbrev IsSimpleModule.block :
    {b : Subalgebra.center O O[G] // IsBlockIdempotent b} :=
  (IsSimpleModule.isIndecomposableModule : IsIndecomposableModule A[G] S).block O

end TauCeti
