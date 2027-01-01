/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import TauCeti.Algebra.MonoidAlgebra.Center.MapDomain
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.CentralCharacter
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Lift
public import TauCeti.RepresentationTheory.GroupAlgebra.RelativeTrace
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.MonoidAlgebra.Jacobson
import TauCeti.RingTheory.Idempotents.Jacobson
import TauCeti.RingTheory.Idempotents.Primitive.Central

/-!
# Domination of blocks

Let `f : G → H` be a surjective homomorphism of finite groups, for instance the quotient map
`G → G ⧸ N` by a normal subgroup, let `R` be a commutative ring and `π : R[G] → R[H]` the algebra
homomorphism induced by `f`. A block `B` of `R[G]` **dominates** a block `B'` of `R[H]` when
`e_{B'} π(e_B) = e_{B'}` (`TauCeti.BlockDominates`).

As `f` is surjective, `π` maps the centre of `R[G]` into the centre of `R[H]`, so `π(e_B)` is a
central idempotent, and the `π(e_B)` for the blocks `B` of `R[G]` are orthogonal with sum `1`. As
`e_{B'}` is primitive, `e_{B'} π(e_B)` is `0` or `e_{B'}`, and it is `e_{B'}` for exactly one `B`.
So every block of `R[H]` is dominated by exactly one block of `R[G]`, and `π(e_B)` is the sum of the
`e_{B'}` for the blocks `B'` that `B` dominates. This sum can be empty: over `𝔽₂`, the map
`S₃ → S₃/A₃` sends the block `ρ + ρ²` to `2 = 0`. When the kernel of `f` is a `p`-group and `R` is a
field of characteristic `p`, every block of `R[G]` dominates some block of `R[H]`.

Over a field, suppose that `B` and `B'` have central characters `λ_B` and `λ_{B'}`, as they do when
the field is algebraically closed. Then `B` dominates `B'` exactly when `λ_{B'}(π(e_B)) = 1`, and in
that case `λ_{B'} ∘ π = λ_B` on the centre of `R[G]`.

## Main definitions

* `TauCeti.BlockDominates f b c`: the relation `c π(b) = c` for `b ∈ Z(R[G])` and `c ∈ Z(R[H])`.

## Main results

* `TauCeti.BlockDominates.mapDomain_ne_zero`: `π(b) ≠ 0` when `b` dominates a nonzero `c`.
* `TauCeti.BlockDominates.mem_relTraceIdeal_map`: domination pushes trace-ideal membership forward
  along a surjection.
* `TauCeti.existsUnique_blockDominates`: over an Artinian ring, every block of `R[H]` is dominated
  by exactly one block of `R[G]`.
* `TauCeti.centerMapDomain_eq_sum_blockDominates`: `π(e_B)` is the sum of the block idempotents
  dominated by `B`; `TauCeti.centerMapDomain_eq_zero_iff`: it is `0` exactly when there are none.
* `TauCeti.IsBlockIdempotent.blockDominates_iff_apply_eq_one`,
  `TauCeti.BlockDominates.comp_centerMapDomain_eq`: domination through central characters.
* `TauCeti.IsBlockIdempotent.blockDominates_principalBlockIdempotent_iff`: the principal block of
  `H` is dominated by the principal block of `G`.
* `TauCeti.IsBlockIdempotent.blockDominates_mulEquiv_iff`: along an isomorphism, domination is
  transport of blocks.
* `TauCeti.blockDominates_centerMapRingHom_iff`: domination is unchanged by an injective change of
  coefficients; `TauCeti.blockDominates_centerMapRingHom_iff_of_henselianRing`: it can be read after
  reduction from `O` to `k`, for `O` Henselian along the kernel of `O → k`.
* `TauCeti.IsBlockIdempotent.exists_blockDominates_of_isPGroup_ker`: if the kernel of `f` is a
  `p`-group, every block dominates a block.

## References

* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  Definition 8.3 and Proposition 8.4, p. 51, the remark after Proposition 8.4, p. 52, and
  Theorem 8.5 (ii), p. 52.
-/

public section

namespace TauCeti

open _root_.MonoidAlgebra
open scoped _root_.MonoidAlgebra

/-! ### The relation -/

section Defs

variable {R G H K : Type*} [CommSemiring R] [Monoid G] [Monoid H] [Monoid K]

/-- **Domination of blocks** along a homomorphism `f : G →* H`: for `b ∈ Z(R[G])` and
`c ∈ Z(R[H])`, the relation `c π(b) = c`, where `π : R[G] → R[H]` is induced by `f`. For `f` the
quotient map `G → G ⧸ N` and block idempotents `b = e_B` and `c = e_{B'}`, it says that the block
`B` of `R[G]` dominates the block `B'` of `R[G ⧸ N]` (Martínez, Definition 8.3 and
Proposition 8.4, p. 51). -/
def BlockDominates (f : G →* H) (b : Subalgebra.center R R[G]) (c : Subalgebra.center R R[H]) :
    Prop :=
  (c : R[H]) * mapDomain f (b : R[G]) = c

/-- Unfolding lemma for `TauCeti.BlockDominates`. -/
theorem blockDominates_iff {f : G →* H} {b : Subalgebra.center R R[G]}
    {c : Subalgebra.center R R[H]} :
    BlockDominates f b c ↔ (c : R[H]) * mapDomain f (b : R[G]) = c :=
  Iff.rfl

/-- For a surjective `f`, domination is an equation in the centre of `R[H]`. -/
theorem blockDominates_iff_mul_centerMapDomain {f : G →* H} (hf : Function.Surjective f)
    {b : Subalgebra.center R R[G]} {c : Subalgebra.center R R[H]} :
    BlockDominates f b c ↔ c * centerMapDomain R f hf b = c := by
  rw [blockDominates_iff, Subtype.ext_iff, Subalgebra.coe_mul, coe_centerMapDomain]

/-- The identity `1` dominates every element. -/
@[simp]
theorem blockDominates_one (f : G →* H) (c : Subalgebra.center R R[H]) :
    BlockDominates f 1 c := by
  simp [blockDominates_iff]

/-- Domination is transitive: if `b` dominates `c` along `f` and `c` dominates `d` along `g`, then
`b` dominates `d` along `g ∘ f`. -/
theorem BlockDominates.trans {f : G →* H} {g : H →* K} {b : Subalgebra.center R R[G]}
    {c : Subalgebra.center R R[H]} {d : Subalgebra.center R R[K]} (h : BlockDominates f b c)
    (h' : BlockDominates g c d) : BlockDominates (g.comp f) b d := by
  rw [blockDominates_iff] at h h' ⊢
  -- `d = d g(c) = d g(c f(b)) = d g(c) (g ∘ f)(b) = d (g ∘ f)(b)`
  have hgf : mapDomain (g.comp f) (b : R[G]) = mapDomain g (mapDomain f (b : R[G])) := by simp
  rw [hgf]
  nth_rw 1 [← h']
  rw [mul_assoc, ← mapDomain_mul, h, h']

/-- **Domination and change of coefficients.** For an injective ring homomorphism `φ : R →+* S`, for
instance an extension of fields, `b` dominates `c` exactly when their images over `S` do. -/
theorem blockDominates_centerMapRingHom_iff {S : Type*} [CommSemiring S] {φ : R →+* S}
    (hφ : Function.Injective φ) {f : G →* H} {b : Subalgebra.center R R[G]}
    {c : Subalgebra.center R R[H]} :
    BlockDominates f (centerMapRingHom G φ b) (centerMapRingHom H φ c) ↔ BlockDominates f b c := by
  rw [blockDominates_iff, blockDominates_iff, coe_centerMapRingHom, coe_centerMapRingHom,
    ← mapRingHom_mapDomain, ← map_mul, (mapRingHom_injective hφ).eq_iff]

/-- If `b` dominates a nonzero element `c`, then the image of `b` under `mapDomain f` is nonzero. -/
theorem BlockDominates.mapDomain_ne_zero {f : G →* H} {b : Subalgebra.center R R[G]}
    {c : Subalgebra.center R R[H]} (h : BlockDominates f b c) (hc : c ≠ 0) :
    mapDomain f (b : R[G]) ≠ 0 := by
  intro h0
  refine hc (Subtype.ext ?_)
  rw [← blockDominates_iff.1 h, h0, mul_zero, ZeroMemClass.coe_zero]

end Defs

/-- **Domination pushes trace-ideal membership forward.** For a surjective homomorphism
`f : G →* H`, if `b ∈ Z(R[G])` dominates `c ∈ Z(R[H])` and `b` is a relative trace from `D` to `G`,
then `c` is a relative trace from `f(D)` to `H`. -/
theorem BlockDominates.mem_relTraceIdeal_map {R G H : Type*} [CommSemiring R] [Group G] [Group H]
    {f : G →* H} (hf : Function.Surjective f) {b : Subalgebra.center R R[G]}
    {c : Subalgebra.center R R[H]} (h : BlockDominates f b c) {D : Subgroup G}
    [(D.subgroupOf ⊤).FiniteIndex]
    (hb : (⟨b, center_le_conjInvariants ⊤ b.property⟩ : conjInvariants R (⊤ : Subgroup G)) ∈
      relTraceIdeal R (le_top : D ≤ ⊤)) :
    haveI : ((D.map f).subgroupOf ⊤).FiniteIndex :=
      Subgroup.map_top_of_surjective f hf ▸ Subgroup.finiteIndex_subgroupOf_map D ⊤ f
    (⟨c, center_le_conjInvariants ⊤ c.property⟩ : conjInvariants R (⊤ : Subgroup H)) ∈
      relTraceIdeal R (le_top : D.map f ≤ ⊤) := by
  have : ((D.map f).subgroupOf ⊤).FiniteIndex :=
    Subgroup.map_top_of_surjective f hf ▸ Subgroup.finiteIndex_subgroupOf_map D ⊤ f
  have hmap := hf.mapDomainRingHom_mem_relTraceIdeal_map_top hb
  have heq : (⟨c, center_le_conjInvariants ⊤ c.property⟩ : conjInvariants R (⊤ : Subgroup H)) =
      ⟨c, center_le_conjInvariants ⊤ c.property⟩ *
        ⟨mapDomainRingHom R f (b : R[G]),
          Subgroup.map_top_of_surjective f hf ▸
            mapDomainRingHom_mem_conjInvariants_map f (center_le_conjInvariants ⊤ b.property)⟩ :=
    Subtype.ext <| by
      simp only [Subalgebra.coe_mul, mapDomainRingHom_apply, blockDominates_iff.1 h]
  rw [heq]
  exact Ideal.mul_mem_left _ _ hmap

/-! ### The dominating block -/

section Unique

variable {R G H : Type*} [CommRing R] [Monoid G] [Monoid H] {f : G →* H}
  {b b' : Subalgebra.center R R[G]} {c : Subalgebra.center R R[H]}

/-- **At most one block dominates.** Two block idempotents of `R[G]` that dominate the same nonzero
element are equal. -/
theorem BlockDominates.eq (h : BlockDominates f b c) (h' : BlockDominates f b' c)
    (hb : IsBlockIdempotent b) (hb' : IsBlockIdempotent b') (hc : c ≠ 0) : b = b' := by
  refine hb.eq_of_commute_of_mul_ne_zero hb' (Commute.all _ _) fun h0 ↦ hc (Subtype.ext ?_)
  rw [blockDominates_iff] at h h'
  rw [← h', ← h, mul_assoc, ← mapDomain_mul, ← Subalgebra.coe_mul, h0, ZeroMemClass.coe_zero,
    mapDomain_zero, mul_zero, ZeroMemClass.coe_zero]

/-- For a central idempotent `b` of `R[G]` and a block idempotent `c` of `R[H]`, `b` dominates `c`
exactly when `c π(b) ≠ 0`. -/
theorem IsBlockIdempotent.blockDominates_iff_mul_ne_zero (hc : IsBlockIdempotent c)
    (hf : Function.Surjective f) (hb : IsIdempotentElem b) :
    BlockDominates f b c ↔ c * centerMapDomain R f hf b ≠ 0 := by
  rw [blockDominates_iff_mul_centerMapDomain hf]
  refine ⟨fun h ↦ by rw [h]; exact hc.ne_zero, fun h ↦ ?_⟩
  exact (hc.mul_eq_zero_or_eq_of_commute (hb.map _) (Commute.all _ _)).resolve_left h

/-- **Exactly one member of a complete family dominates.** Let `e` be a complete orthogonal family
of idempotents of the centre of `R[G]`. Every block idempotent of `R[H]` is dominated by exactly one
`e i`. -/
theorem IsBlockIdempotent.existsUnique_blockDominates_of_completeOrthogonalIdempotents {ι : Type*}
    [Fintype ι] {e : ι → Subalgebra.center R R[G]} (he : CompleteOrthogonalIdempotents e)
    (hc : IsBlockIdempotent c) (hf : Function.Surjective f) : ∃! i, BlockDominates f (e i) c := by
  simp only [blockDominates_iff_mul_centerMapDomain hf]
  exact (he.map (centerMapDomain R f hf).toRingHom).existsUnique_mul_eq_of_isPrimitiveIdempotent hc

/-- **Every block of `H` is dominated by exactly one block of `G`** (Martínez, Proposition 8.4,
p. 51), over an Artinian commutative ring and for a surjective homomorphism `f : G →* H` from a
finite group. -/
theorem existsUnique_blockDominates [IsArtinianRing R] [Finite G] (hf : Function.Surjective f)
    (hc : IsBlockIdempotent c) :
    ∃! b : Subalgebra.center R R[G], IsBlockIdempotent b ∧ BlockDominates f b c := by
  obtain ⟨n, e, he, hep⟩ := exists_completeOrthogonalIdempotents_isBlockIdempotent R G
  obtain ⟨i, hi, -⟩ := hc.existsUnique_blockDominates_of_completeOrthogonalIdempotents he hf
  exact ⟨e i, ⟨hep i, hi⟩, fun b hb ↦ hb.2.eq hi hb.1 (hep i) hc.ne_zero⟩

end Unique

/-! ### The image of a block idempotent -/

section Image

variable {R G H : Type*} [CommRing R] [Monoid G] [Monoid H] {f : G →* H}
  {b : Subalgebra.center R R[G]}

open Classical in
/-- **The image of a block idempotent is the sum of the blocks it dominates** (Martínez,
Proposition 8.4, p. 51). For a central idempotent `b` of `R[G]`, a surjective `f` and a complete
orthogonal family `c` of block idempotents of `R[H]`, `π(b)` is the sum of the `c j` that `b`
dominates. -/
theorem centerMapDomain_eq_sum_blockDominates {κ : Type*} [Fintype κ]
    {c : κ → Subalgebra.center R R[H]} (hc : CompleteOrthogonalIdempotents c)
    (hcp : ∀ j, IsBlockIdempotent (c j)) (hf : Function.Surjective f) (hb : IsIdempotentElem b) :
    centerMapDomain R f hf b = ∑ j with BlockDominates f b (c j), c j := by
  simp only [blockDominates_iff_mul_centerMapDomain hf]
  exact hc.eq_sum_filter_of_isIdempotentElem hcp (hb.map (centerMapDomain R f hf))

/-- **A central idempotent dominates no block exactly when its image is `0`**, over an Artinian
commutative ring and for a surjective homomorphism onto a finite group. -/
theorem centerMapDomain_eq_zero_iff [IsArtinianRing R] [Finite H] (hf : Function.Surjective f)
    (hb : IsIdempotentElem b) :
    centerMapDomain R f hf b = 0 ↔
      ∀ c : Subalgebra.center R R[H], IsBlockIdempotent c → ¬ BlockDominates f b c := by
  classical
  refine ⟨fun h c hc hbc ↦ hc.ne_zero ?_, fun h ↦ ?_⟩
  · rw [← (blockDominates_iff_mul_centerMapDomain hf).1 hbc, h, mul_zero]
  · obtain ⟨n, e, he, hep⟩ := exists_completeOrthogonalIdempotents_isBlockIdempotent R H
    rw [centerMapDomain_eq_sum_blockDominates he hep hf hb,
      Finset.filter_eq_empty_iff.2 fun j _ ↦ h (e j) (hep j), Finset.sum_empty]

end Image

/-! ### Isomorphisms -/

/-- **Domination along an isomorphism is transport of blocks.** For an isomorphism `σ : G ≃* H`,
the block `b` of `R[G]` dominates the block `c` of `R[H]` exactly when `c` is the image of `b`. For
the quotient by the trivial subgroup this says that domination is equality of blocks. -/
theorem IsBlockIdempotent.blockDominates_mulEquiv_iff {R G H : Type*} [CommRing R] [Monoid G]
    [Monoid H] (σ : G ≃* H) {b : Subalgebra.center R R[G]} {c : Subalgebra.center R R[H]}
    (hb : IsBlockIdempotent b) (hc : IsBlockIdempotent c) :
    BlockDominates σ.toMonoidHom b c ↔
      c = Subalgebra.centerCongr (MonoidAlgebra.domCongr R R σ) b := by
  have hb' := hb.domCongr σ
  have hσ : Function.Surjective σ.toMonoidHom := σ.surjective
  rw [hc.blockDominates_iff_mul_ne_zero hσ hb.isIdempotentElem,
    centerMapDomain_mulEquiv]
  refine ⟨hc.eq_of_commute_of_mul_ne_zero hb' (Commute.all _ _), fun h ↦ ?_⟩
  rw [← h, hc.isIdempotentElem.eq]
  exact hc.ne_zero

/-! ### Central characters -/

section CentralCharacter

variable {G H : Type*} [Monoid G] [Monoid H] {f : G →* H}

/-- **Domination through central characters** (Martínez, p. 52). Let `c` be a block idempotent of
`R[H]` with a central character `φ`, an `R`-algebra homomorphism `Z(R[H]) → R` with `φ(c) = 1`. A
central idempotent `b` of `R[G]` dominates `c` exactly when `φ(π(b)) = 1`. -/
theorem IsBlockIdempotent.blockDominates_iff_apply_eq_one {R : Type*} [CommRing R]
    {b : Subalgebra.center R R[G]} {c : Subalgebra.center R R[H]} (hc : IsBlockIdempotent c)
    (hf : Function.Surjective f) (hb : IsIdempotentElem b)
    {φ : Subalgebra.center R R[H] →ₐ[R] R} (hφ : φ c = 1) :
    BlockDominates f b c ↔ φ (centerMapDomain R f hf b) = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ (hc.blockDominates_iff_mul_ne_zero hf hb).2 fun h0 ↦ ?_⟩
  · have := congrArg φ ((blockDominates_iff_mul_centerMapDomain hf).1 h)
    rwa [map_mul, hφ, one_mul] at this
  · have h1 := congrArg φ h0
    rw [map_mul, hφ, h, mul_one, map_zero] at h1
    exact hc.ne_zero (by rw [← one_smul R c, h1, zero_smul])

variable {k : Type*} [Field k] [Finite G] {b : Subalgebra.center k k[G]}
  {c : Subalgebra.center k k[H]}

/-- **The central character of a dominating block** (Martínez, p. 52). If the block `b` of `k[G]`
dominates `c`, and `ψ` and `φ` are central characters of `b` and `c`, then `φ ∘ π = ψ` on the
centre of `k[G]`. -/
theorem BlockDominates.comp_centerMapDomain_eq (h : BlockDominates f b c)
    (hf : Function.Surjective f) (hb : IsBlockIdempotent b)
    {ψ : Subalgebra.center k k[G] →ₐ[k] k} (hψ : ψ b = 1)
    {φ : Subalgebra.center k k[H] →ₐ[k] k} (hφ : φ c = 1) :
    φ.comp (centerMapDomain k f hf) = ψ := by
  refine hb.algHom_ext ?_ hψ
  have := congrArg φ ((blockDominates_iff_mul_centerMapDomain hf).1 h)
  rwa [map_mul, hφ, one_mul] at this

/-- Over an algebraically closed field, a block `B` of `k[G]` dominates a block `B'` of `k[H]`
exactly when `λ_{B'} ∘ π = λ_B` (Martínez, p. 52). -/
theorem IsBlockIdempotent.blockDominates_iff_centralCharacter_comp_eq [Finite H] [IsAlgClosed k]
    (hb : IsBlockIdempotent b) (hc : IsBlockIdempotent c) (hf : Function.Surjective f) :
    BlockDominates f b c ↔
      hc.centralCharacter.comp (centerMapDomain k f hf) = hb.centralCharacter := by
  rw [hb.eq_centralCharacter_iff, AlgHom.comp_apply,
    hc.blockDominates_iff_apply_eq_one hf hb.isIdempotentElem hc.centralCharacter_self]

/-- **The principal block of `H` is dominated by the principal block of `G`**, and by no other
block. For `H` trivial this describes the block dominating the only block of `k[H]`. -/
theorem IsBlockIdempotent.blockDominates_principalBlockIdempotent_iff [Finite H]
    (hb : IsBlockIdempotent b) (hf : Function.Surjective f) :
    BlockDominates f b (principalBlockIdempotent k H) ↔ b = principalBlockIdempotent k G := by
  rw [(isBlockIdempotent_principalBlockIdempotent k H).blockDominates_iff_apply_eq_one hf
    hb.isIdempotentElem (centerAugmentation_principalBlockIdempotent k H),
    hb.eq_principalBlockIdempotent_iff, centerAugmentation_centerMapDomain]
  exact ⟨fun h ↦ h ▸ one_ne_zero,
    (centerAugmentation_eq_zero_or_one hb.isIdempotentElem).resolve_left⟩

end CentralCharacter

/-! ### Reduction to the residue field -/

/-- **Domination can be read after reduction.** Let `O` be Henselian along the kernel `I` of a
surjective ring homomorphism `π : O →+* k`, for instance a complete discrete valuation ring with
residue field `k`. A central idempotent `b` of `O[G]` dominates a central idempotent `c` of `O[H]`
exactly when the reduction of `b` dominates the reduction of `c`. -/
theorem blockDominates_centerMapRingHom_iff_of_henselianRing {O k G H : Type*} [CommRing O]
    [CommRing k] [Monoid G] [Group H] [Finite H] (I : Ideal O) [HenselianRing O I] {π : O →+* k}
    (hπ : Function.Surjective π) (hker : RingHom.ker π = I) {f : G →* H}
    (hf : Function.Surjective f) {b : Subalgebra.center O O[G]} {c : Subalgebra.center O O[H]}
    (hb : IsIdempotentElem b) (hc : IsIdempotentElem c) :
    BlockDominates f (centerMapRingHom G π b) (centerMapRingHom H π c) ↔
      BlockDominates f b c := by
  rw [blockDominates_iff_mul_centerMapDomain hf, blockDominates_iff_mul_centerMapDomain hf,
    centerMapDomain_centerMapRingHom, ← map_mul]
  exact (bijOn_centerMapRingHom_isIdempotentElem I hπ hker).injOn.eq_iff
    (hc.mul (hb.map (centerMapDomain O f hf))) hc

/-! ### Kernels that are `p`-groups -/

/-- **Every block dominates a block when the kernel is a `p`-group** (Martínez, Theorem 8.5 (ii),
p. 52). Over a field of characteristic `p`, if the kernel of the surjective homomorphism
`f : G →* H` of finite groups is a `p`-group, then every block of `k[G]` dominates some block of
`k[H]`. -/
theorem IsBlockIdempotent.exists_blockDominates_of_isPGroup_ker {k G H : Type*} [Field k] [Group G]
    [Finite G] [Group H] {p : ℕ} [Fact p.Prime] [CharP k p] {f : G →* H}
    (hf : Function.Surjective f) (hker : IsPGroup p f.ker) {b : Subalgebra.center k k[G]}
    (hb : IsBlockIdempotent b) :
    ∃ c : Subalgebra.center k k[H], IsBlockIdempotent c ∧ BlockDominates f b c := by
  have : Finite H := Finite.of_surjective f hf
  by_contra! h
  have h0 := (centerMapDomain_eq_zero_iff hf hb.isIdempotentElem).2 h
  -- The kernel of `k[G] → k[H]` lies in the Jacobson radical, which has no nonzero idempotent.
  refine hb.ne_zero (Subtype.ext (hb.isIdempotentElem_val.eq_zero_of_mem_jacobson
    (MonoidAlgebra.ker_mapDomainRingHom_le_jacobson f hker ?_)))
  rw [RingHom.mem_ker, mapDomainRingHom_apply, ← coe_centerMapDomain f hf, h0,
    ZeroMemClass.coe_zero]

end TauCeti
