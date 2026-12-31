/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters
public import TauCeti.RepresentationTheory.Simple.Inflation
import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum.Quotient
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.CharacterTable.Inflation
import TauCeti.RepresentationTheory.Quotient
import TauCeti.RingTheory.Idempotents.Primitive.RingHom

/-!
# Blocks of a quotient group

Let `f : G →* H` be a surjective homomorphism of groups with kernel `N`, for instance the quotient
map `G →* G ⧸ N` of a normal subgroup. It induces a homomorphism of centres
`Z(R[G]) →ₐ[R] Z(R[H])` (`MonoidAlgebra.centerMapDomain`). The image of a block idempotent `b` of
`R[G]` is a central idempotent of `R[H]`. If `1` is a finite sum of orthogonal block idempotents of
`R[H]`, for instance for `R` a field and `H` finite, then this image is a sum of some of them, those
of the blocks that `b` **dominates**. The results of the section `Domination` hold for a surjective
homomorphism of monoids.

* If `G` is finite and `R` embeds in a commutative Artinian ring, for instance if `R` is a domain,
  every block of `R[H]` is dominated by exactly one block of `R[G]`. This is a partition of the
  blocks of `R[H]`, not a bijection: a block of `R[G]` may dominate several blocks, or none.
* If `N` is a finite `p`-group and `p` lies in the Jacobson radical of `R`, for instance if `R` is a
  field of characteristic `p` or a local ring with such a residue field, then every block of `R[G]`
  has nonzero image (`TauCeti.MonoidAlgebra.centerMapDomain_ne_zero_of_isPGroup`). So it dominates
  at least one block, if `1` is a finite sum of orthogonal block idempotents of `R[H]`.
* If `N` is finite and `|N|` is a unit of `R`, then the blocks of `R[H]` are in bijection with the
  blocks `b` of `R[G]` below the central idempotent `e_N = |N|⁻¹ ∑_{n ∈ N} n`, that is, with
  `b e_N = b`; the blocks not below `e_N` map to `0`. Corresponding blocks have the same characters
  and the same simple modules, by inflation, and the principal blocks correspond.

## Main results

* `TauCeti.IsBlockIdempotent.existsUnique_centerMapDomain_mul_eq_self`: every block of `R[H]` is
  dominated by exactly one block of `R[G]`.
* `TauCeti.exists_centerMapDomain_eq_sum`: if `1` is a finite sum of orthogonal block idempotents of
  `R[H]`, the image of a central idempotent is a sum of some of them.
* `TauCeti.bijOn_inflate_blockSimpleClasses_inter_range`: the simple modules of the image of `b`
  are, by inflation, the inflated simple modules of `b`.
* `TauCeti.bijOn_centerMapDomain_isBlockIdempotent`: the blocks of `R[H]` as the blocks of `R[G]`
  below `e_N`.
* `TauCeti.bijOn_comp_blockCharacters`, `TauCeti.bijOn_inflate_blockSimpleClasses`: the characters
  and the simple modules of corresponding blocks.
* `TauCeti.bijOn_inflate_blockSimpleClasses_of_isPGroup`: for a `p`-group kernel and a field of
  characteristic `p`, the simple modules of a block are the inflations of those of its image. If `1`
  is a finite sum of orthogonal block idempotents of `R[H]`, these are the simple modules of the
  blocks it dominates.
* `TauCeti.centerMapDomain_principalBlockIdempotent_mul_principalBlockIdempotent_eq_right`: for
  finite groups, the principal block of `k[G]` dominates that of `k[H]`, for every kernel.
* `TauCeti.centerMapDomain_principalBlockIdempotent`: if moreover `|N|` is nonzero in `k`, the
  principal block idempotent of `k[G]` maps to that of `k[H]`.

## References

* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  Corollary 8.2, Proposition 8.4 and Theorem 8.5, pp. 51-52.
* B. Sambale, *Blocks of Finite Groups and Their Invariants*, Theorems 1.23 and 1.24, p. 18.
-/

public section

open CategoryTheory MonoidAlgebra
open scoped MonoidAlgebra

namespace TauCeti

section Domination

variable {G H : Type*} [Monoid G] [Monoid H] (f : G →* H) (hf : Function.Surjective f)

/-- **Every block of a quotient is dominated by exactly one block.** Let `R` be a commutative
ring with an embedding `φ` in a commutative Artinian ring `K`, for instance a domain in its field of
fractions or an Artinian ring in itself, `G` a finite monoid and `f : G →* H` a surjection. Then
every block idempotent `c` of `R[H]` lies below the image of exactly one block idempotent of
`R[G]`. -/
theorem IsBlockIdempotent.existsUnique_centerMapDomain_mul_eq_self {R K : Type*} [CommRing R]
    [CommRing K] [IsArtinianRing K] {φ : R →+* K} (hφ : Function.Injective φ) [Finite G]
    {c : Subalgebra.center R R[H]} (hc : IsBlockIdempotent c) :
    ∃! b : Subalgebra.center R R[G], IsBlockIdempotent b ∧ centerMapDomain R f hf b * c = c :=
  IsPrimitiveIdempotent.existsUnique_map_mul_eq_self
    (C := Subalgebra.center K K[G]) (centerMapRingHom_injective G hφ)
    (centerMapDomain R f hf).toRingHom hc

/-- **The image of a block is a sum of blocks of the quotient.** If `1` is a sum of orthogonal block
idempotents `c i` of `R[H]`, the image in `R[H]` of a central idempotent of `R[G]`, in particular of
a block idempotent, is the sum of some of them. -/
theorem exists_centerMapDomain_eq_sum {R : Type*} [CommRing R] {b : Subalgebra.center R R[G]}
    (hb : IsIdempotentElem b) {ι : Type*} [Fintype ι] {c : ι → Subalgebra.center R R[H]}
    (hc : CompleteOrthogonalIdempotents c) (hcp : ∀ i, IsBlockIdempotent (c i)) :
    ∃ s : Finset ι, centerMapDomain R f hf b = ∑ i ∈ s, c i :=
  hc.exists_eq_sum_of_isIdempotentElem hcp (hb.map _)

variable {f}

/-- **The simple modules of the image of a block.** For `b ∈ O[G]`, a simple class `c` of `H`
belongs to the image of `b` in `O[H]` if and only if its inflation belongs to `b`. -/
@[simp]
theorem inflate_mem_blockSimpleClasses_iff {O k : Type*} [CommSemiring O] [Field k] [Algebra O k]
    {b : O[G]} (c : SimpleFDRepClasses k H) :
    SimpleFDRepClasses.inflate f hf c ∈ blockSimpleClasses k b ↔
      c ∈ blockSimpleClasses k (mapDomain f b) := by
  induction c using SimpleFDRepClasses.ind with | h X hX
  have := FDRep.simple_comp_of_surjective hf X
  rw [SimpleFDRepClasses.inflate_mk, mk_mem_blockSimpleClasses_iff, mk_mem_blockSimpleClasses_iff,
    FDRep.of_ρ', mapRingHom_mapDomain, Representation.asAlgebraHom_mapDomain]

/-- **The inflated simple modules of a block.** For `b ∈ O[G]`, inflation is a bijection from the
simple classes of the image of `b` in `O[H]` onto the simple classes of `b` that are inflated from
`H`. -/
theorem bijOn_inflate_blockSimpleClasses_inter_range {O k : Type*} [CommSemiring O] [Field k]
    [Algebra O k] (b : O[G]) :
    Set.BijOn (SimpleFDRepClasses.inflate f hf) (blockSimpleClasses k (mapDomain f b))
      (blockSimpleClasses k b ∩ Set.range (SimpleFDRepClasses.inflate f hf)) := by
  have h : blockSimpleClasses k (mapDomain f b) =
      SimpleFDRepClasses.inflate f hf ⁻¹' blockSimpleClasses k b :=
    Set.ext fun c ↦ (inflate_mem_blockSimpleClasses_iff hf c).symm
  rw [h, ← Set.image_preimage_eq_inter_range]
  exact (SimpleFDRepClasses.inflate_injective f hf).bijOn_image

/-- **The principal block dominates the principal block**: the principal block of `k[H]` lies below
the image of the principal block of `k[G]`. -/
theorem centerMapDomain_principalBlockIdempotent_mul_principalBlockIdempotent_eq_right {k : Type*}
    [Field k] [Finite G] [Finite H] :
    centerMapDomain k f hf (principalBlockIdempotent k G) * principalBlockIdempotent k H =
      principalBlockIdempotent k H := by
  have hH := isBlockIdempotent_principalBlockIdempotent k H
  rw [mul_comm]
  refine (hH.mul_eq_zero_or_eq_of_commute
    ((isBlockIdempotent_principalBlockIdempotent k G).isIdempotentElem.map _)
    (Commute.all _ _)).resolve_left fun h ↦ one_ne_zero (α := k) ?_
  have h' := congrArg (centerAugmentation k H) h
  rwa [map_mul, centerAugmentation_centerMapDomain, centerAugmentation_principalBlockIdempotent,
    centerAugmentation_principalBlockIdempotent, one_mul, map_zero] at h'

end Domination

variable {G H : Type*} [Group G] [Group H] (f : G →* H) (hf : Function.Surjective f)

section Inflation

variable {f} {O : Type*} [CommSemiring O]

include hf in
/-- The inflation of a character of the image of `b` in `O[H]` is a character of `b`. -/
theorem comp_mem_blockCharacters {K : Type*} [Field K] [Algebra O K] {b : O[G]} {χ : H → K}
    (hχ : χ ∈ blockCharacters K (mapDomain f b)) : χ ∘ f ∈ blockCharacters K b := by
  obtain ⟨n, ρ, hρ, rfl, h⟩ := mem_blockCharacters_iff.1 hχ
  rw [mapRingHom_mapDomain, Representation.asAlgebraHom_mapDomain] at h
  exact mem_blockCharacters_iff.2
    ⟨n, ρ.comp f, (f.isIrreducible_comp_surjective_iff hf ρ).2 hρ, ρ.character_comp f, h⟩

include hf in
/-- **The characters of the image of a block.** For `b ∈ O[G]`, a function `χ` on `H` is a character
of the image of `b` in `O[H]` if and only if its inflation is a character of `b`. -/
theorem comp_mem_blockCharacters_iff {K : Type*} [Field K] [CharZero K] [Algebra O K]
    {b : O[G]} {χ : H → K} :
    χ ∘ f ∈ blockCharacters K b ↔ χ ∈ blockCharacters K (mapDomain f b) := by
  refine ⟨fun h ↦ ?_, comp_mem_blockCharacters hf⟩
  obtain ⟨n, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.1 <|
    (comp_mem_irreducibleCharacters_iff hf).1 (blockCharacters_subset_irreducibleCharacters K b h)
  have := (f.isIrreducible_comp_surjective_iff hf ρ).2 hρ
  rwa [← Representation.character_comp, character_mem_blockCharacters_iff,
    ← Representation.asAlgebraHom_mapDomain, ← mapRingHom_mapDomain,
    ← character_mem_blockCharacters_iff] at h

/-- **For a `p`-group kernel, the simple modules of a block are inflated** from the simple modules
of its image in `O[H]`, over a field of exponential characteristic `p`. If the image of `b` is a sum
of orthogonal block idempotents, these are the simple modules of the blocks that `b` dominates. -/
theorem bijOn_inflate_blockSimpleClasses_of_isPGroup {k : Type*} [Field k] [Algebra O k] (p : ℕ)
    [ExpChar k p] (hp : IsPGroup p f.ker) (b : O[G]) :
    Set.BijOn (SimpleFDRepClasses.inflate f hf) (blockSimpleClasses k (mapDomain f b))
      (blockSimpleClasses k b) := by
  simpa only [(SimpleFDRepClasses.inflate_bijective_of_isPGroup f hf p hp).surjective.range_eq,
    Set.inter_univ] using bijOn_inflate_blockSimpleClasses_inter_range (k := k) hf b

variable {N : Subgroup G} [Fintype N]

/-- **The simple modules of a block below `e_N` are inflated** from those of its image in `O[H]`,
where `N` is the kernel of the surjection `f : G →* H`. -/
theorem bijOn_inflate_blockSimpleClasses {k : Type*} [Field k] [Algebra O k] (hN : f.ker = N)
    {b : O[G]} (hb : b * groupAlgebraSubgroupAverage O N = b) :
    Set.BijOn (SimpleFDRepClasses.inflate f hf) (blockSimpleClasses k (mapDomain f b))
      (blockSimpleClasses k b) := by
  have : N.Normal := hN ▸ inferInstance
  have hrange : blockSimpleClasses k b ⊆ Set.range (SimpleFDRepClasses.inflate f hf) := by
    intro c hc
    induction c using SimpleFDRepClasses.ind with | h X hX
    rw [SimpleFDRepClasses.mk_mem_range_inflate_iff, hN]
    exact Representation.le_ker_of_asAlgebraHom_mapRingHom_eq_one X.ρ
      (fun n hn ↦ single_mul_eq_self_of_mul_groupAlgebraSubgroupAverage_eq_self hb hn)
      ((mk_mem_blockSimpleClasses_iff X).1 hc)
  simpa only [Set.inter_eq_left.2 hrange] using
    bijOn_inflate_blockSimpleClasses_inter_range (k := k) hf b

include hf in
/-- **The characters of a block below `e_N` are inflated** from those of its image in `O[H]`, where
`N` is the kernel of the surjection `f : G →* H`. -/
theorem bijOn_comp_blockCharacters {K : Type*} [Field K] [Algebra O K] (hN : f.ker = N)
    {b : O[G]} (hb : b * groupAlgebraSubgroupAverage O N = b) :
    Set.BijOn (fun χ : H → K ↦ χ ∘ f) (blockCharacters K (mapDomain f b))
      (blockCharacters K b) := by
  have : N.Normal := hN ▸ inferInstance
  refine ⟨fun χ hχ ↦ comp_mem_blockCharacters hf hχ, hf.injective_comp_right.injOn,
    fun χ hχ ↦ ?_⟩
  obtain ⟨n, ρ, hρ, rfl, h⟩ := mem_blockCharacters_iff.1 hχ
  -- `N` acts trivially on a representation on which `b` acts as the identity, so it descends.
  obtain ⟨σ, rfl⟩ := (ρ.exists_comp_eq_iff_ker_le hf).2 <| hN ▸
    ρ.le_ker_of_asAlgebraHom_mapRingHom_eq_one
      (fun n hn ↦ single_mul_eq_self_of_mul_groupAlgebraSubgroupAverage_eq_self hb hn) h
  rw [← Representation.asAlgebraHom_mapDomain, ← mapRingHom_mapDomain] at h
  exact ⟨σ.character, mem_blockCharacters_iff.2
    ⟨n, σ, (f.isIrreducible_comp_surjective_iff hf σ).1 hρ, rfl, h⟩, (σ.character_comp f).symm⟩

end Inflation

section PrimeToP

variable {N : Subgroup G} [Fintype N] {f}

/-- **The blocks of the quotient by a normal `p'`-subgroup.** Let `f : G →* H` be a surjection whose
kernel `N` is finite of order a unit of `R`. Then `R[G] → R[H]` restricts to a bijection from the
block idempotents of `R[G]` below `e_N` onto the block idempotents of `R[H]`. -/
theorem bijOn_centerMapDomain_isBlockIdempotent {R : Type*} [CommRing R]
    (hR : IsUnit (Nat.card N : R)) (hN : f.ker = N) :
    Set.BijOn (centerMapDomain R f hf)
      {b | IsBlockIdempotent b ∧ (b : R[G]) * groupAlgebraSubgroupAverage R N = b}
      {c | IsBlockIdempotent c} := by
  have : N.Normal := hN ▸ inferInstance
  convert bijOn_isPrimitiveIdempotent_of_surjective (F := (centerMapDomain R f hf).toRingHom)
    (centerMapDomain_surjective_of_isUnit_natCard hf (by rwa [hN]))
    (isIdempotentElem_centerGroupAlgebraSubgroupAverage R N) fun x ↦
      centerMapDomain_eq_zero_iff_mul_centerGroupAlgebraSubgroupAverage_eq_zero hR hf hN using 1
  ext b
  exact and_congr_right fun _ ↦ mul_centerGroupAlgebraSubgroupAverage_eq_self_iff.symm

/-- **The blocks not below `e_N` vanish in the quotient**: if the order of the kernel `N` is a unit
of `R`, a block idempotent of `R[G]` maps to `0` in `R[H]` exactly when it is not below `e_N`. -/
theorem IsBlockIdempotent.centerMapDomain_eq_zero_iff {R : Type*} [CommRing R]
    (hR : IsUnit (Nat.card N : R)) (hN : f.ker = N) {b : Subalgebra.center R R[G]}
    (hb : IsBlockIdempotent b) :
    centerMapDomain R f hf b = 0 ↔ (b : R[G]) * groupAlgebraSubgroupAverage R N ≠ b := by
  have : N.Normal := hN ▸ inferInstance
  rw [centerMapDomain_eq_zero_iff_mul_centerGroupAlgebraSubgroupAverage_eq_zero hR hf hN, Ne,
    ← mul_centerGroupAlgebraSubgroupAverage_eq_self_iff]
  exact ⟨fun h h' ↦ hb.ne_zero (h'.symm.trans h),
    (hb.mul_eq_zero_or_eq_of_commute (isIdempotentElem_centerGroupAlgebraSubgroupAverage R N)
      (Commute.all _ _)).resolve_right⟩

end PrimeToP

section Principal

variable {f} {k : Type*} [Field k]

variable {N : Subgroup G} [Fintype N]

/-- **The principal block lies below `e_N`** for a normal subgroup `N` of order prime to the
characteristic. -/
theorem principalBlockIdempotent_mul_groupAlgebraSubgroupAverage_eq_left [Finite G] [N.Normal]
    (hk : (Nat.card N : k) ≠ 0) :
    (principalBlockIdempotent k G : k[G]) * groupAlgebraSubgroupAverage k N =
      principalBlockIdempotent k G := by
  -- Otherwise the principal block would vanish in `k[G ⧸ N]`, but its image has augmentation `1`.
  by_contra h
  have hf : Function.Surjective (QuotientGroup.mk' N) := QuotientGroup.mk'_surjective N
  have h0 := ((isBlockIdempotent_principalBlockIdempotent k G).centerMapDomain_eq_zero_iff hf
    (isUnit_iff_ne_zero.2 hk) (QuotientGroup.ker_mk' N)).2 h
  apply one_ne_zero (α := k)
  rw [← centerAugmentation_principalBlockIdempotent k G, ← centerAugmentation_centerMapDomain hf,
    h0, map_zero]

/-- **`B₀(G ⧸ N)` is `B₀(G)`** for a normal subgroup `N` of order prime to the characteristic, here
the kernel of `f : G →* H`: the principal block idempotent of `k[G]` maps to that of `k[H]`. -/
theorem centerMapDomain_principalBlockIdempotent [Finite G] [Finite H]
    (hk : (Nat.card f.ker : k) ≠ 0) :
    centerMapDomain k f hf (principalBlockIdempotent k G) = principalBlockIdempotent k H := by
  have := Fintype.ofFinite f.ker
  have hb := (bijOn_centerMapDomain_isBlockIdempotent hf (isUnit_iff_ne_zero.2 hk) rfl).mapsTo
    ⟨isBlockIdempotent_principalBlockIdempotent k G,
      principalBlockIdempotent_mul_groupAlgebraSubgroupAverage_eq_left hk⟩
  exact hb.eq_principalBlockIdempotent_iff.2 (by
    rw [centerAugmentation_centerMapDomain, centerAugmentation_principalBlockIdempotent]
    exact one_ne_zero)

end Principal

end TauCeti
