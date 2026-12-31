/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Domination.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.SimpleModules
public import TauCeti.RepresentationTheory.Simple.Inflation
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Character.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Inflation and domination of blocks

Let `f : G → H` be a surjective homomorphism of groups, for instance the quotient map `G → G ⧸ N`
by a normal subgroup, and suppose that the block `B` of `O[G]` dominates the block `B'` of `O[H]`
(`TauCeti.BlockDominates`), that is `e_{B'} π(e_B) = e_{B'}`. An element `x` of `O[G]` acts on the
inflation of a representation `ρ` of `H` as `π(x)` acts on `ρ`. If `e_{B'}` acts on `ρ` as the
identity, so does `π(e_B)`. So inflation carries the irreducible characters of `B'` into those of
`B`, and the simple modules of `B'` into those of `B`.

Conversely, `B` dominates `B'` as soon as the inflation of one irreducible character of `B'` lies in
`B`, so domination can be defined by `Irr(B') ⊆ Irr(B)`, the characters of `H` being read as
characters of `G`.

## Main results

* `TauCeti.BlockDominates.asAlgebraHom_comp_eq_one`,
  `TauCeti.IsBlockIdempotent.blockDominates_of_asAlgebraHom_eq_one`: domination is detected by the
  action on one nonzero representation on which `e_{B'}` acts as the identity.
* `TauCeti.BlockDominates.comp_mem_blockCharacters`: inflation carries `Irr(B')` into `Irr(B)`.
* `TauCeti.blockDominates_iff_comp_mem_blockCharacters`,
  `TauCeti.blockDominates_iff_mapsTo_blockCharacters`: domination is detected by one irreducible
  character of `B'`, and by all of them.
* `TauCeti.BlockDominates.inflate_mem_blockSimpleClasses`: inflation carries the simple modules of
  `B'` to simple modules of `B`.
* `TauCeti.blockDominates_iff_inflate_mem_blockSimpleClasses`,
  `TauCeti.blockDominates_iff_mapsTo_blockSimpleClasses_of_ne_zero`: domination is detected by one
  simple module of `B'`, and by all of them;
  `TauCeti.blockDominates_iff_mapsTo_blockSimpleClasses`: the case `O = k`.

## References

* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  Corollary 8.2, Definition 8.3 and Proposition 8.4, p. 51.
-/

public section

open CategoryTheory

namespace TauCeti

open _root_.MonoidAlgebra
open scoped _root_.MonoidAlgebra

section Action

variable {O k V G H : Type*} [CommSemiring O] [CommSemiring k] [Algebra O k] [AddCommMonoid V]
  [Module k V] [Monoid G] [Monoid H] {f : G →* H} {b : Subalgebra.center O O[G]}
  {c : Subalgebra.center O O[H]}

/-- **A dominating element acts as the identity on inflations.** If `b` dominates `c` and `c` acts
as the identity on the representation `ρ` of `H`, then `b` acts as the identity on the inflation
`ρ ∘ f`. -/
theorem BlockDominates.asAlgebraHom_comp_eq_one (h : BlockDominates f b c)
    {ρ : Representation k H V}
    (hρ : ρ.asAlgebraHom (mapRingHom H (algebraMap O k) (c : O[H])) = 1) :
    Representation.asAlgebraHom (ρ.comp f) (mapRingHom G (algebraMap O k) (b : O[G])) = 1 := by
  have := congrArg (fun x ↦ ρ.asAlgebraHom (mapRingHom H (algebraMap O k) x))
    (blockDominates_iff.1 h)
  simpa only [map_mul, hρ, one_mul, mapRingHom_mapDomain,
    Representation.asAlgebraHom_mapDomain] using this

/-- **Domination is detected by one representation.** Let `c` be a block idempotent of `O[H]` that
acts as the identity on a nonzero representation `ρ` of `H`. If a central idempotent `b` of `O[G]`
acts as the identity on the inflation `ρ ∘ f`, then `b` dominates `c`. -/
theorem IsBlockIdempotent.blockDominates_of_asAlgebraHom_eq_one {O : Type*} [CommRing O]
    [Algebra O k] {b : Subalgebra.center O O[G]} {c : Subalgebra.center O O[H]} [Nontrivial V]
    (hc : IsBlockIdempotent c) (hf : Function.Surjective f) (hb : IsIdempotentElem b)
    {ρ : Representation k H V}
    (hρc : ρ.asAlgebraHom (mapRingHom H (algebraMap O k) (c : O[H])) = 1)
    (hρb : Representation.asAlgebraHom (ρ.comp f) (mapRingHom G (algebraMap O k) (b : O[G])) = 1) :
    BlockDominates f b c := by
  refine (hc.blockDominates_iff_mul_ne_zero hf hb).2 fun h0 ↦ ?_
  -- `c π(b) = 0` acts on `ρ` as the identity.
  have h1 := congrArg (fun x : Subalgebra.center O O[H] ↦
    ρ.asAlgebraHom (mapRingHom H (algebraMap O k) (x : O[H]))) h0
  simp [mapRingHom_mapDomain, hρc, hρb] at h1

end Action

/-! ### Ordinary characters -/

section Characters

variable {O G H K : Type*} [Group G] [Group H] [Field K] {f : G →* H}

/-- **Inflation carries `Irr(B')` into `Irr(B)`** when `B` dominates `B'` (Martínez, Corollary 8.2
and Proposition 8.4, p. 51): for `χ ∈ blockCharacters K c`, the character `χ ∘ f` of `G` lies in
`blockCharacters K b`. -/
theorem BlockDominates.comp_mem_blockCharacters [CommSemiring O] [Algebra O K]
    {b : Subalgebra.center O O[G]} {c : Subalgebra.center O O[H]} (h : BlockDominates f b c)
    (hf : Function.Surjective f) {χ : H → K} (hχ : χ ∈ blockCharacters K (c : O[H])) :
    χ ∘ f ∈ blockCharacters K (b : O[G]) := by
  obtain ⟨n, ρ, hρ, rfl, hc⟩ := mem_blockCharacters_iff.1 hχ
  exact mem_blockCharacters_iff.2 ⟨n, ρ.comp f, (f.isIrreducible_comp_surjective_iff hf ρ).2 hρ,
    Representation.character_comp ρ f, h.asAlgebraHom_comp_eq_one hc⟩

variable [CommRing O] [Algebra O K] [CharZero K] {b : Subalgebra.center O O[G]}
  {c : Subalgebra.center O O[H]}

/-- **Domination is detected by one irreducible character.** Let `χ` be an irreducible character of
the block `c` of `O[H]`. A central idempotent `b` of `O[G]` dominates `c` exactly when the inflation
`χ ∘ f` belongs to `b`. -/
theorem blockDominates_iff_comp_mem_blockCharacters (hf : Function.Surjective f)
    (hb : IsIdempotentElem b) (hc : IsBlockIdempotent c) {χ : H → K}
    (hχ : χ ∈ blockCharacters K (c : O[H])) :
    BlockDominates f b c ↔ χ ∘ f ∈ blockCharacters K (b : O[G]) := by
  refine ⟨fun h ↦ h.comp_mem_blockCharacters hf hχ, fun h ↦ ?_⟩
  obtain ⟨n, ρ, hρ, rfl, hρc⟩ := mem_blockCharacters_iff.1 hχ
  have := hρ.nontrivial
  have : Representation.IsIrreducible (ρ.comp f) :=
    (f.isIrreducible_comp_surjective_iff hf ρ).2 hρ
  rw [← Representation.character_comp, character_mem_blockCharacters_iff] at h
  exact hc.blockDominates_of_asAlgebraHom_eq_one hf hb hρc h

/-- **Domination through ordinary characters** (Martínez, Definition 8.3 and Proposition 8.4,
p. 51). Let `O` embed in the field `K` of characteristic zero. A central idempotent `b` of `O[G]`
dominates the block `c` of `O[H]` exactly when inflation carries every irreducible character of `c`
to an irreducible character of `b`. -/
theorem blockDominates_iff_mapsTo_blockCharacters [Finite H] [FaithfulSMul O K]
    (hf : Function.Surjective f) (hb : IsIdempotentElem b) (hc : IsBlockIdempotent c) :
    BlockDominates f b c ↔
      Set.MapsTo (fun χ : H → K ↦ χ ∘ f) (blockCharacters K (c : O[H]))
        (blockCharacters K (b : O[G])) := by
  refine ⟨fun h _ ↦ h.comp_mem_blockCharacters hf, fun h ↦ ?_⟩
  obtain ⟨χ, hχ⟩ := blockCharacters_nonempty K hc.isIdempotentElem hc.ne_zero
  exact (blockDominates_iff_comp_mem_blockCharacters hf hb hc hχ).2 (h hχ)

end Characters

/-! ### Simple modules -/

section SimpleModules

universe u v w

variable {O : Type*} {k : Type u} {G : Type v} {H : Type w} [Field k] [Monoid G] [Monoid H]
  {f : G →* H}

/-- **Inflation carries `IBr(B')` into `IBr(B)`** when `B` dominates `B'` (Martínez, Corollary 8.2
and Proposition 8.4, p. 51): the inflation of the class of a simple module of `c` is the class of a
simple module of `b`. -/
theorem BlockDominates.inflate_mem_blockSimpleClasses [CommSemiring O] [Algebra O k]
    {b : Subalgebra.center O O[G]} {c : Subalgebra.center O O[H]} (h : BlockDominates f b c)
    (hf : Function.Surjective f) {x : SimpleFDRepClasses k H}
    (hx : x ∈ blockSimpleClasses k (c : O[H])) :
    SimpleFDRepClasses.inflate f hf x ∈ blockSimpleClasses k (b : O[G]) := by
  induction x using SimpleFDRepClasses.ind with
  | h X hX =>
    rw [mk_mem_blockSimpleClasses_iff] at hx
    rw [SimpleFDRepClasses.inflate_mk, mk_mem_blockSimpleClasses_iff, FDRep.of_ρ']
    exact h.asAlgebraHom_comp_eq_one (ρ := X.ρ) hx

/-- **Domination is detected by one simple module.** Let `x` be the class of a simple module of the
block `c` of `O[H]`. A central idempotent `b` of `O[G]` dominates `c` exactly when the inflation of
`x` belongs to `b`. -/
theorem blockDominates_iff_inflate_mem_blockSimpleClasses [CommRing O] [Algebra O k]
    {b : Subalgebra.center O O[G]} {c : Subalgebra.center O O[H]} (hf : Function.Surjective f)
    (hb : IsIdempotentElem b) (hc : IsBlockIdempotent c) {x : SimpleFDRepClasses k H}
    (hx : x ∈ blockSimpleClasses k (c : O[H])) :
    BlockDominates f b c ↔ SimpleFDRepClasses.inflate f hf x ∈ blockSimpleClasses k (b : O[G]) := by
  refine ⟨fun h ↦ h.inflate_mem_blockSimpleClasses hf hx, fun h ↦ ?_⟩
  induction x using SimpleFDRepClasses.ind with
  | h X hX =>
    have := (FDRep.isIrreducible_of_simple X).nontrivial
    rw [mk_mem_blockSimpleClasses_iff] at hx
    rw [SimpleFDRepClasses.inflate_mk, mk_mem_blockSimpleClasses_iff, FDRep.of_ρ'] at h
    exact hc.blockDominates_of_asAlgebraHom_eq_one hf hb hx h

/-- **Domination through simple modules** (Martínez, Proposition 8.4, p. 51). Let `c` be a block of
`O[H]` whose image in `k[H]` is nonzero, for instance any block when `O` is a complete discrete
valuation ring with residue field `k`. A central idempotent `b` of `O[G]` dominates `c` exactly when
inflation carries every simple module of `c` over `k` to a simple module of `b`. -/
theorem blockDominates_iff_mapsTo_blockSimpleClasses_of_ne_zero [CommRing O] [Algebra O k]
    [Finite H] {b : Subalgebra.center O O[G]} {c : Subalgebra.center O O[H]}
    (hf : Function.Surjective f) (hb : IsIdempotentElem b) (hc : IsBlockIdempotent c)
    (h0 : centerMapRingHom H (algebraMap O k) c ≠ 0) :
    BlockDominates f b c ↔
      Set.MapsTo (SimpleFDRepClasses.inflate f hf) (blockSimpleClasses k (c : O[H]))
        (blockSimpleClasses k (b : O[G])) := by
  refine ⟨fun h _ ↦ h.inflate_mem_blockSimpleClasses hf, fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := blockSimpleClasses_nonempty (hc.isIdempotentElem.map _) h0
  rw [blockSimpleClasses_centerMapRingHom] at hx
  exact (blockDominates_iff_inflate_mem_blockSimpleClasses hf hb hc hx).2 (h hx)

/-- **Domination through simple modules, over a field** `k` (Martínez, Proposition 8.4, p. 51): a
central idempotent `b` of `k[G]` dominates the block `c` of `k[H]` exactly when inflation carries
every simple module of `c` to a simple module of `b`. -/
theorem blockDominates_iff_mapsTo_blockSimpleClasses [Finite H] {b : Subalgebra.center k k[G]}
    {c : Subalgebra.center k k[H]} (hf : Function.Surjective f) (hb : IsIdempotentElem b)
    (hc : IsBlockIdempotent c) :
    BlockDominates f b c ↔
      Set.MapsTo (SimpleFDRepClasses.inflate f hf) (blockSimpleClasses k (c : k[H]))
        (blockSimpleClasses k (b : k[G])) :=
  blockDominates_iff_mapsTo_blockSimpleClasses_of_ne_zero hf hb hc <|
    (map_ne_zero_iff _ (centerMapRingHom_injective H (FaithfulSMul.algebraMap_injective k k))).2
      hc.ne_zero

end SimpleModules

end TauCeti
