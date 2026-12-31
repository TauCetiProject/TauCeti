/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Center.MapDomain
public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Principal
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.SimpleModules
public import TauCeti.RepresentationTheory.Simple.Inflation
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Algebra.MonoidAlgebra.Jacobson
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum.Quotient
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.CharacterTable.Inflation
import TauCeti.RepresentationTheory.Induction.Clifford.Basic
import TauCeti.RepresentationTheory.Induction.Restriction
import TauCeti.RepresentationTheory.Quotient
import TauCeti.RingTheory.Idempotents.Jacobson
import TauCeti.RingTheory.Idempotents.Primitive.Central
import TauCeti.RingTheory.Idempotents.Primitive.RingHom

/-!
# Blocks of a quotient group

Let `f : G →* H` be a surjective homomorphism of groups with kernel `N`, for instance the quotient
map `G →* G ⧸ N` of a normal subgroup. It induces a homomorphism of centres
`Z(R[G]) →ₐ[R] Z(R[H])` (`MonoidAlgebra.centerMapDomain`). The image of a block idempotent `b` of
`R[G]` is a central idempotent of `R[H]`, hence a sum of block idempotents of `R[H]`, those of the
blocks that `b` **dominates**.

* For `R` a domain and `G` finite, every block of `R[H]` is dominated by exactly one block of
  `R[G]`. This is a partition of the blocks of `R[H]`, not a bijection: a block of `R[G]` may
  dominate several blocks, or none.
* If `N` is a `p`-group and `R` is a field of characteristic `p`, or a local ring with such a
  residue field, then every block of `R[G]` dominates at least one block.
* If `|N|` is a unit of `R`, then the blocks of `R[H]` are in bijection with the blocks `b` of
  `R[G]` below the central idempotent `e_N = |N|⁻¹ ∑_{n ∈ N} n`, that is, with `b e_N = b`; the
  blocks not below `e_N` map to `0`. Corresponding blocks have the same characters and the same
  simple modules, by inflation, and the principal blocks correspond.

## Main results

* `TauCeti.IsBlockIdempotent.existsUnique_centerMapDomain_mul_eq_self`: every block of `R[H]` is
  dominated by exactly one block of `R[G]`.
* `TauCeti.exists_centerMapDomain_eq_sum`: the image of a central idempotent is a sum of blocks.
* `TauCeti.centerMapDomain_ne_zero_of_isPGroup`, `TauCeti.centerMapDomain_ne_zero_of_isLocalRing`:
  for a `p`-group kernel, no nonzero central idempotent maps to `0`.
* `TauCeti.bijOn_centerMapDomain_isBlockIdempotent`: the blocks of `R[H]` as the blocks of `R[G]`
  below `e_N`.
* `TauCeti.bijOn_comp_blockCharacters`, `TauCeti.bijOn_inflate_blockSimpleClasses`: the characters
  and the simple modules of corresponding blocks.
* `TauCeti.bijOn_inflate_blockSimpleClasses_of_isPGroup`: for a `p`-group kernel, the simple modules
  of a block are the inflations of those of the blocks it dominates.
* `TauCeti.centerMapDomain_principalBlockIdempotent`: `B₀(H)` corresponds to `B₀(G)`.

## References

* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  Corollary 8.2, Proposition 8.4 and Theorem 8.5, pp. 51-52.
* B. Sambale, *Blocks of Finite Groups and Their Invariants*, Theorems 1.23 and 1.24, p. 18.
-/

public section

open CategoryTheory MonoidAlgebra
open scoped MonoidAlgebra

namespace TauCeti

variable {G H : Type*} [Group G] [Group H] (f : G →* H) (hf : Function.Surjective f)

section Domination

/-- **Every block of a quotient is dominated by exactly one block.** Let `R` be a domain, `G` a
finite group and `f : G →* H` a surjection. Then every block idempotent `c` of `R[H]` lies below the
image of exactly one block idempotent of `R[G]`. -/
theorem IsBlockIdempotent.existsUnique_centerMapDomain_mul_eq_self {R : Type*} [CommRing R]
    [IsDomain R] [Finite G] {c : Subalgebra.center R R[H]} (hc : IsBlockIdempotent c) :
    ∃! b : Subalgebra.center R R[G], IsBlockIdempotent b ∧ centerMapDomain R f hf b * c = c :=
  IsPrimitiveIdempotent.existsUnique_map_mul_eq_self
    (C := Subalgebra.center (FractionRing R) (FractionRing R)[G])
    (centerMapRingHom_injective G (IsFractionRing.injective R (FractionRing R)))
    (centerMapDomain R f hf).toRingHom hc

/-- **The image of a block is a sum of blocks of the quotient.** If `1` is a sum of orthogonal block
idempotents `c i` of `R[H]`, the image in `R[H]` of a central idempotent of `R[G]`, in particular of
a block idempotent, is the sum of some of them. -/
theorem exists_centerMapDomain_eq_sum {R : Type*} [CommRing R] {b : Subalgebra.center R R[G]}
    (hb : IsIdempotentElem b) {ι : Type*} [Fintype ι] {c : ι → Subalgebra.center R R[H]}
    (hc : CompleteOrthogonalIdempotents c) (hcp : ∀ i, IsBlockIdempotent (c i)) :
    ∃ s : Finset ι, centerMapDomain R f hf b = ∑ i ∈ s, c i :=
  hc.exists_eq_sum_of_isIdempotentElem hcp (hb.map _)

end Domination

section PGroup

variable (p : ℕ) [Fact p.Prime]

/-- **A block survives in the quotient by a normal `p`-subgroup.** For a field of characteristic `p`
and a surjection `f : G →* H` whose kernel is a finite `p`-group, a nonzero central idempotent of
`k[G]` has nonzero image in `k[H]`, so a block of `k[G]` dominates at least one block of `k[H]`. -/
theorem centerMapDomain_ne_zero_of_isPGroup {k : Type*} [Field k] [CharP k p] [Finite f.ker]
    (hp : IsPGroup p f.ker) {b : Subalgebra.center k k[G]} (hb : IsIdempotentElem b)
    (h0 : b ≠ 0) : centerMapDomain k f hf b ≠ 0 := fun h ↦ h0 <| Subtype.ext <|
  (hb.map (Subalgebra.center k k[G]).val).eq_zero_of_mem_jacobson <|
    MonoidAlgebra.ker_mapDomainRingHom_le_jacobson f hp <| RingHom.mem_ker.2 <|
      (mapDomainRingHom_apply ..).trans <|
        (coe_centerMapDomain f hf b).symm.trans (congrArg Subtype.val h)

/-- **A block survives in the quotient by a normal `p`-subgroup**, over a local ring `R` in whose
residue field `p` is `0`: a nonzero central idempotent of `R[G]` has nonzero image in `R[H]`. -/
theorem centerMapDomain_ne_zero_of_isLocalRing {R : Type*} [CommRing R] [IsLocalRing R] [Finite G]
    (hpR : ¬ IsUnit (p : R)) (hp : IsPGroup p f.ker) {b : Subalgebra.center R R[G]}
    (hb : IsIdempotentElem b) (h0 : b ≠ 0) : centerMapDomain R f hf b ≠ 0 := by
  intro h
  have := (IsLocalRing.charP_residueField_iff (R := R) Fact.out).2
    ((IsLocalRing.mem_maximalIdeal _).2 hpR)
  refine h0 <| Subtype.ext <|
    (hb.map (Subalgebra.center R R[G]).val).eq_zero_of_mem_jacobson <|
      MonoidAlgebra.ker_mapDomainRingHom_comp_mapRingHom_le_jacobson
        (φ := IsLocalRing.residue R) IsLocalRing.residue_surjective ?_ f hp ?_
  · rw [IsLocalRing.ker_residue, IsLocalRing.ringJacobson_eq_maximalIdeal]
  · have hb0 : mapDomain f (b : R[G]) = 0 :=
      (coe_centerMapDomain f hf b).symm.trans (congrArg Subtype.val h)
    rw [RingHom.mem_ker, RingHom.comp_apply, mapDomainRingHom_apply, ← mapRingHom_mapDomain]
    exact (congrArg _ hb0).trans (map_zero _)

end PGroup

section Inflation

/-- An element of `O[G]` fixed by left multiplication by a subgroup `N`, if it acts as the identity
on a representation, forces `N` to act trivially. -/
theorem _root_.Representation.le_ker_of_asAlgebraHom_mapRingHom_eq_one {O K V : Type*}
    [CommSemiring O] [CommSemiring K] [Algebra O K] [AddCommMonoid V] [Module K V]
    (ρ : Representation K G V) {N : Subgroup G} {b : O[G]} (hb : ∀ n ∈ N, of O G n * b = b)
    (h : ρ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 1) : N ≤ ρ.ker := fun n hn ↦ by
  have := congrArg (fun x ↦ ρ.asAlgebraHom (mapRingHom G (algebraMap O K) x)) (hb n hn)
  simpa [h] using this

variable {f} {O : Type*} [CommSemiring O]

/-- **A block of `H` contains a simple module exactly when the blocks of `G` dominating it contain
its inflation**: for `b ∈ O[G]`, the simple class `c` of `H` belongs to the image of `b` in `O[H]`
if and only if its inflation belongs to `b`. -/
theorem inflate_mem_blockSimpleClasses_iff {k : Type*} [Field k] [Algebra O k] {b : O[G]}
    (c : SimpleFDRepClasses k H) :
    SimpleFDRepClasses.inflate f hf c ∈ blockSimpleClasses k b ↔
      c ∈ blockSimpleClasses k (mapDomain f b) := by
  induction c using SimpleFDRepClasses.ind with | h X hX
  have := FDRep.simple_comp_of_surjective hf X
  rw [SimpleFDRepClasses.inflate_mk, mk_mem_blockSimpleClasses_iff, mk_mem_blockSimpleClasses_iff,
    FDRep.of_ρ', mapRingHom_mapDomain, Representation.asAlgebraHom_mapDomain]

include hf in
/-- **The characters of the image of a block.** For `b ∈ O[G]`, a function `χ` on `H` is a character
of the image of `b` in `O[H]` if and only if its inflation is a character of `b`. -/
theorem comp_mem_blockCharacters_iff {K : Type*} [Field K] [CharZero K] [Algebra O K]
    {b : O[G]} {χ : H → K} :
    χ ∘ f ∈ blockCharacters K b ↔ χ ∈ blockCharacters K (mapDomain f b) := by
  have key (hχ : χ ∈ irreducibleCharacters K H) :
      χ ∘ f ∈ blockCharacters K b ↔ χ ∈ blockCharacters K (mapDomain f b) := by
    obtain ⟨n, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.1 hχ
    have := (f.isIrreducible_comp_surjective_iff hf ρ).2 hρ
    rw [character_mem_blockCharacters_iff, ← Representation.character_comp,
      character_mem_blockCharacters_iff, mapRingHom_mapDomain,
      Representation.asAlgebraHom_mapDomain]
  exact ⟨fun h ↦ (key ((comp_mem_irreducibleCharacters_iff hf).1
    (blockCharacters_subset_irreducibleCharacters K b h))).1 h,
    fun h ↦ (key (blockCharacters_subset_irreducibleCharacters K _ h)).2 h⟩

/-- **For a `p`-group kernel, the simple modules of a block are inflated** from the simple modules
of the blocks it dominates, over a field of characteristic `p`. -/
theorem bijOn_inflate_blockSimpleClasses_of_isPGroup {k : Type*} [Field k] [Algebra O k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (hp : IsPGroup p f.ker) (b : O[G]) :
    Set.BijOn (SimpleFDRepClasses.inflate f hf) (blockSimpleClasses k (mapDomain f b))
      (blockSimpleClasses k b) := by
  refine ⟨fun c hc ↦ (inflate_mem_blockSimpleClasses_iff hf c).2 hc,
    (SimpleFDRepClasses.inflate_injective f hf).injOn, fun c hc ↦ ?_⟩
  obtain ⟨d, rfl⟩ := (SimpleFDRepClasses.inflate_bijective_of_isPGroup f hf p hp).surjective c
  exact ⟨d, (inflate_mem_blockSimpleClasses_iff hf d).1 hc, rfl⟩

variable {N : Subgroup G} [Fintype N]

/-- An element below `e_N` is fixed by left multiplication by `N`. -/
private theorem of_mul_eq_self_of_mul_average_eq_self [N.Normal] {b : O[G]}
    (hb : b * groupAlgebraSubgroupAverage O N = b) {n : G} (hn : n ∈ N) : of O G n * b = b := by
  have hc := Subalgebra.mem_center_iff.1 (groupAlgebraSubgroupAverage_mem_center O N) b
  rw [← hb, hc, ← mul_assoc, of_apply, single_mul_groupAlgebraSubgroupAverage O N ⟨n, hn⟩]

/-- **The simple modules of a block below `e_N` are inflated** from those of its image in `O[H]`,
where `N` is the kernel of the surjection `f : G →* H`. -/
theorem bijOn_inflate_blockSimpleClasses {k : Type*} [Field k] [Algebra O k] (hN : f.ker = N)
    {b : O[G]} (hb : b * groupAlgebraSubgroupAverage O N = b) :
    Set.BijOn (SimpleFDRepClasses.inflate f hf) (blockSimpleClasses k (mapDomain f b))
      (blockSimpleClasses k b) := by
  have : N.Normal := hN ▸ inferInstance
  refine ⟨fun c hc ↦ (inflate_mem_blockSimpleClasses_iff hf c).2 hc,
    (SimpleFDRepClasses.inflate_injective f hf).injOn, fun c hc ↦ ?_⟩
  obtain ⟨d, rfl⟩ : c ∈ Set.range (SimpleFDRepClasses.inflate (k := k) f hf) := by
    induction c using SimpleFDRepClasses.ind with | h X hX
    rw [SimpleFDRepClasses.mk_mem_range_inflate_iff, hN]
    exact Representation.le_ker_of_asAlgebraHom_mapRingHom_eq_one X.ρ
      (fun n hn ↦ of_mul_eq_self_of_mul_average_eq_self hb hn)
      ((mk_mem_blockSimpleClasses_iff X).1 hc)
  exact ⟨d, (inflate_mem_blockSimpleClasses_iff hf d).1 hc, rfl⟩

include hf in
/-- **The characters of a block below `e_N` are inflated** from those of its image in `O[H]`, where
`N` is the kernel of the surjection `f : G →* H`. -/
theorem bijOn_comp_blockCharacters {K : Type*} [Field K] [CharZero K] [Algebra O K]
    (hN : f.ker = N) {b : O[G]} (hb : b * groupAlgebraSubgroupAverage O N = b) :
    Set.BijOn (fun χ : H → K ↦ χ ∘ f) (blockCharacters K (mapDomain f b))
      (blockCharacters K b) := by
  have : N.Normal := hN ▸ inferInstance
  refine ⟨fun χ hχ ↦ (comp_mem_blockCharacters_iff hf).2 hχ, hf.injective_comp_right.injOn,
    fun χ hχ ↦ ?_⟩
  obtain ⟨n, ρ, hρ, rfl, h⟩ := mem_blockCharacters_iff.1 hχ
  have hker : f.ker ≤ ρ.ker := hN ▸ ρ.le_ker_of_asAlgebraHom_mapRingHom_eq_one
    (fun n hn ↦ of_mul_eq_self_of_mul_average_eq_self hb hn) h
  have := ρ.isSemisimpleRepresentation_comp_subtype_of_isIrreducible (N := f.ker)
  obtain ⟨χ, -, hχ'⟩ := (bijOn_comp_irreducibleCharacters hf).surjOn
    ⟨mem_irreducibleCharacters_iff.2 ⟨n, ρ, hρ, rfl⟩, ρ.le_ker_iff_forall_character_eq.1 hker⟩
  exact ⟨χ, (comp_mem_blockCharacters_iff hf).1
    ((congrArg (· ∈ blockCharacters K b) hχ').mpr hχ), hχ'⟩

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
  let e : Subalgebra.center R R[G] :=
    ⟨groupAlgebraSubgroupAverage R N, groupAlgebraSubgroupAverage_mem_center R N⟩
  have he : IsIdempotentElem e :=
    Subtype.ext (isIdempotentElem_groupAlgebraSubgroupAverage R N).eq
  have hker (x : R[G]) : mapDomain f x = 0 ↔ x * groupAlgebraSubgroupAverage R N = 0 :=
    mapDomain_eq_zero_iff_mul_groupAlgebraSubgroupAverage_eq_zero hR hN
  -- A preimage `y` of a central element need not be central, but `y e_N` is, with the same image.
  have hsurj : Function.Surjective (centerMapDomain R f hf) := by
    intro c
    obtain ⟨y, hy⟩ := mapDomainAlgHom_surjective (k := R) (R := R) hf (c : R[H])
    rw [mapDomainAlgHom_apply] at hy
    have hmul (a b : R[G]) : mapDomain f (a * b) = mapDomain f a * mapDomain f b :=
      map_mul (mapDomainRingHom R f) a b
    have hcen : y * groupAlgebraSubgroupAverage R N ∈ Subalgebra.center R R[G] := by
      refine Subalgebra.mem_center_iff.2 fun z ↦ ?_
      have h0 : mapDomain f (z * y - y * z) = 0 := by
        rw [← mapDomainRingHom_apply, map_sub, mapDomainRingHom_apply, mapDomainRingHom_apply, hmul,
          hmul, hy, Subalgebra.mem_center_iff.1 c.property, sub_self]
      rw [hker, sub_mul, sub_eq_zero] at h0
      rw [← mul_assoc, h0, mul_assoc, mul_assoc, Subalgebra.mem_center_iff.1 e.property z]
    refine ⟨⟨_, hcen⟩, Subtype.ext ?_⟩
    rw [coe_centerMapDomain, hmul, hy, mapDomain_groupAlgebraSubgroupAverage hR hN.ge, mul_one]
  have key := bijOn_isPrimitiveIdempotent_of_surjective (F := (centerMapDomain R f hf).toRingHom)
    hsurj he fun x ↦ by
      have := hker x
      rw [← coe_centerMapDomain f hf] at this
      exact ⟨fun h ↦ Subtype.ext (this.1 (congrArg Subtype.val h)),
        fun h ↦ Subtype.ext (this.2 (congrArg Subtype.val h))⟩
  convert key using 1
  ext b
  exact and_congr_right fun _ ↦ ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

/-- **The blocks not below `e_N` vanish in the quotient**: if the order of the kernel `N` is a unit
of `R`, a block idempotent of `R[G]` maps to `0` in `R[H]` exactly when it is not below `e_N`. -/
theorem IsBlockIdempotent.centerMapDomain_eq_zero_iff {R : Type*} [CommRing R]
    (hR : IsUnit (Nat.card N : R)) (hN : f.ker = N) {b : Subalgebra.center R R[G]}
    (hb : IsBlockIdempotent b) :
    centerMapDomain R f hf b = 0 ↔ (b : R[G]) * groupAlgebraSubgroupAverage R N ≠ b := by
  have : N.Normal := hN ▸ inferInstance
  let e : Subalgebra.center R R[G] :=
    ⟨groupAlgebraSubgroupAverage R N, groupAlgebraSubgroupAverage_mem_center R N⟩
  have he : IsIdempotentElem e :=
    Subtype.ext (isIdempotentElem_groupAlgebraSubgroupAverage R N).eq
  have h1 : centerMapDomain R f hf b = 0 ↔ b * e = 0 := by
    rw [Subtype.ext_iff, coe_centerMapDomain, Subtype.ext_iff]
    exact mapDomain_eq_zero_iff_mul_groupAlgebraSubgroupAverage_eq_zero hR hN
  have h2 : (b : R[G]) * groupAlgebraSubgroupAverage R N = b ↔ b * e = b :=
    ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  rw [h1, Ne, h2]
  exact ⟨fun h h' ↦ hb.ne_zero (h'.symm.trans h),
    (hb.mul_eq_zero_or_eq_of_commute he (Commute.all _ _)).resolve_right⟩

end PrimeToP

section Principal

variable {f} {k : Type*} [Field k]

/-- The augmentation is compatible with `Z(R[G]) → Z(R[H])`. -/
theorem centerAugmentation_centerMapDomain {R : Type*} [CommRing R]
    (b : Subalgebra.center R R[G]) :
    centerAugmentation R H (centerMapDomain R f hf b) = centerAugmentation R G b := by
  rw [centerAugmentation_apply, centerAugmentation_apply, coe_centerMapDomain,
    ← augmentation_comp_mapDomainRingHom R f, RingHom.comp_apply, mapDomainRingHom_apply]

/-- **The principal block dominates the principal block**: the principal block of `k[H]` lies below
the image of the principal block of `k[G]`. -/
theorem centerMapDomain_principalBlockIdempotent_mul [Finite G] [Finite H] :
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

variable {N : Subgroup G} [Fintype N]

/-- **The principal block lies below `e_N`** for a normal subgroup `N` of order prime to the
characteristic. -/
theorem principalBlockIdempotent_mul_groupAlgebraSubgroupAverage [Finite G] [N.Normal]
    (hk : (Nat.card N : k) ≠ 0) :
    (principalBlockIdempotent k G : k[G]) * groupAlgebraSubgroupAverage k N =
      principalBlockIdempotent k G := by
  -- The augmentation of `b₀ e_N` is `1`, so `b₀ e_N` is not `0`.
  have hb := isBlockIdempotent_principalBlockIdempotent k G
  let e : Subalgebra.center k k[G] :=
    ⟨groupAlgebraSubgroupAverage k N, groupAlgebraSubgroupAverage_mem_center k N⟩
  have he : IsIdempotentElem e :=
    Subtype.ext (isIdempotentElem_groupAlgebraSubgroupAverage k N).eq
  have hf : Function.Surjective (QuotientGroup.mk' N) := QuotientGroup.mk'_surjective N
  have hmap : centerMapDomain k _ hf e = 1 := Subtype.ext <| (coe_centerMapDomain ..).trans <|
    mapDomain_groupAlgebraSubgroupAverage (isUnit_iff_ne_zero.2 hk) (QuotientGroup.ker_mk' N).ge
  have haug : centerAugmentation k G e = 1 := by
    rw [← centerAugmentation_centerMapDomain hf, hmap, map_one]
  have h := (hb.mul_eq_zero_or_eq_of_commute he (Commute.all _ _)).resolve_left fun h ↦
    one_ne_zero (α := k) <| by
      have h' := congrArg (centerAugmentation k G) h
      rwa [map_mul, centerAugmentation_principalBlockIdempotent, haug, one_mul, map_zero] at h'
  exact congrArg Subtype.val h

/-- **`B₀(G ⧸ N)` is `B₀(G)`** for a normal subgroup `N` of order prime to the characteristic, here
the kernel of `f : G →* H`: the principal block idempotent of `k[G]` maps to that of `k[H]`. -/
theorem centerMapDomain_principalBlockIdempotent [Finite G] [Finite H]
    (hk : (Nat.card f.ker : k) ≠ 0) :
    centerMapDomain k f hf (principalBlockIdempotent k G) = principalBlockIdempotent k H := by
  have := Fintype.ofFinite f.ker
  have hb := (bijOn_centerMapDomain_isBlockIdempotent hf (isUnit_iff_ne_zero.2 hk) rfl).mapsTo
    ⟨isBlockIdempotent_principalBlockIdempotent k G,
      principalBlockIdempotent_mul_groupAlgebraSubgroupAverage hk⟩
  exact hb.eq_principalBlockIdempotent_iff.2 (by
    rw [centerAugmentation_centerMapDomain, centerAugmentation_principalBlockIdempotent]
    exact one_ne_zero)

end Principal

end TauCeti
