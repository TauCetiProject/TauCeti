/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Center.MapDomain
public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum
public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Basis
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Basic
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.GroupAlgebra.Average

/-!
# The principal block of a group algebra

The augmentation `ε : R[G] → R` restricts to an `R`-algebra homomorphism on the centre `Z(R[G])`
(`TauCeti.centerAugmentation`). Over a domain it sends every central idempotent to `0` or `1`.
Every `R`-algebra homomorphism `ψ : Z(R[G]) → R`, such as `ε`, sends at most one block idempotent
to `1`: two block idempotents `e ≠ f` are orthogonal, so `ψ(e) ψ(f) = ψ(e f) = 0`. Over a field
`k` and for a finite group `G`, the block idempotents sum to `1`, so exactly one of them has value
`1` under `ψ`. For `ψ = ε` this is the idempotent of the **principal block** `B₀(G)`
(`TauCeti.principalBlockIdempotent`); every other block idempotent has augmentation `0`.

The trivial module lies in the principal block: an element `x ∈ k[G]` acts on the trivial
representation as multiplication by `ε(x)` (`Representation.asAlgebraHom_trivial`), so the
principal block idempotent acts as the identity and every other block idempotent acts as `0`.

For the trivial group the augmentation is injective, and the principal block idempotent is `1`.
When `|G|` is invertible in `k`, the principal block idempotent is the averaging idempotent
`|G|⁻¹ ∑ g` (`GroupAlgebra.average`): it is central, and `x e = ε(x) e` for every `x`, so every
central idempotent below it is `0` or `e`. Over `𝔽₂` and for `G = C₃` this is `1 + r + r²`.

## Main definitions

* `TauCeti.centerAugmentation R G`: the augmentation on the centre `Z(R[G])`.
* `TauCeti.principalBlockIdempotent k G`: the block idempotent of augmentation `1`.

## Main results

* `TauCeti.centerAugmentation_centerMapDomain`: the augmentation on centres is natural along
  surjective homomorphisms of monoids.
* `TauCeti.centerAugmentation_classSumCenter`: the augmentation of a class sum is the size of the
  class.
* `TauCeti.centerAugmentation_eq_zero_or_one`: over a domain, central idempotents have
  augmentation `0` or `1`.
* `TauCeti.IsBlockIdempotent.eq_of_apply_eq_one`: an `R`-algebra homomorphism `Z(R[G]) → R`
  takes the value `1` at most at one block idempotent.
* `TauCeti.existsUnique_isBlockIdempotent_apply_eq_one`: over a field and for a finite group, a
  `k`-algebra homomorphism `Z(k[G]) → k` takes the value `1` at exactly one block idempotent.
* `TauCeti.principalBlockIdempotent_mul_eq_zero_iff`,
  `TauCeti.principalBlockIdempotent_mul_eq_left_iff`: the product of the principal block idempotent
  `e` with a central idempotent `f` is `0` or `e`, according to whether the augmentation of `f`
  vanishes.
* `TauCeti.IsBlockIdempotent.eq_principalBlockIdempotent_iff`: a block idempotent is the principal
  one exactly when its augmentation is nonzero.
* `TauCeti.centerCongr_domCongr_principalBlockIdempotent`: a group isomorphism carries the
  principal block idempotent to the principal block idempotent.
* `TauCeti.asAlgebraHom_trivial_principalBlockIdempotent`: the principal block idempotent acts as
  the identity on the trivial module, and
  `TauCeti.IsBlockIdempotent.asAlgebraHom_trivial_eq_zero`: every other block idempotent acts as
  `0`.
* `TauCeti.principalBlockIdempotent_eq_one_of_subsingleton`: for the trivial group the principal
  block idempotent is `1`.
* `TauCeti.coe_principalBlockIdempotent_eq_average`: when `|G|` is invertible in `k`, the principal
  block idempotent is `|G|⁻¹ ∑ g`.
* `TauCeti.mapDomain_subtype_principalBlockIdempotent`: for a subgroup `N` of order nonzero in `k`,
  the principal block idempotent of `k[N]`, as an element of `k[G]`, is `|N|⁻¹ ∑_{n ∈ N} n`.

## References

* B. Sambale, *Blocks of Finite Groups and Their Invariants*, Lecture Notes in Mathematics 2127,
  Definition 1.2, p. 14.
-/

public section

noncomputable section

namespace TauCeti

open MonoidAlgebra

variable (R G : Type*) [CommRing R] [Monoid G]

/-- The augmentation `ε : R[G] → R`, restricted to the centre `Z(R[G])`, as an `R`-algebra
homomorphism. -/
def centerAugmentation : Subalgebra.center R (MonoidAlgebra R G) →ₐ[R] R :=
  (lift R R G 1).comp (Subalgebra.center R (MonoidAlgebra R G)).val

variable {R G}

@[simp]
theorem centerAugmentation_apply (b : Subalgebra.center R (MonoidAlgebra R G)) :
    centerAugmentation R G b = augmentation R G b := by
  simp [centerAugmentation, lift_one_apply]

/-- **The augmentation on centres is natural**: along a surjective homomorphism `f : G →* H`, the
map `Z(R[G]) → Z(R[H])` preserves the augmentation. -/
theorem centerAugmentation_centerMapDomain {H : Type*} [Monoid H] (f : G →* H)
    (hf : Function.Surjective f) (b : Subalgebra.center R (MonoidAlgebra R G)) :
    centerAugmentation R H (centerMapDomain R f hf b) = centerAugmentation R G b := by
  rw [centerAugmentation_apply, centerAugmentation_apply, coe_centerMapDomain,
    ← augmentation_comp_mapDomainRingHom R f, RingHom.comp_apply, mapDomainRingHom_apply]

/-- The augmentation of the class sum of a conjugacy class `C` of a finite group is `|C|`. -/
theorem centerAugmentation_classSumCenter {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (C : ConjClasses G) :
    centerAugmentation R G (classSumCenter C) = (Nat.card C.carrier : R) := by
  rw [centerAugmentation_apply, classSumCenter_coe, augmentation_classSum]

/-- Over a domain, the augmentation of a central idempotent is `0` or `1`. -/
theorem centerAugmentation_eq_zero_or_one [IsDomain R]
    {b : Subalgebra.center R (MonoidAlgebra R G)} (hb : IsIdempotentElem b) :
    centerAugmentation R G b = 0 ∨ centerAugmentation R G b = 1 :=
  IsIdempotentElem.iff_eq_zero_or_one.mp (hb.map (centerAugmentation R G))

/-- **At most one block idempotent has value `1` under a character of the centre**: for an
`R`-algebra homomorphism `ψ : Z(R[G]) → R`, two block idempotents with nonzero product are equal,
and the product of two block idempotents of value `1` has value `1`. -/
theorem IsBlockIdempotent.eq_of_apply_eq_one (ψ : Subalgebra.center R (MonoidAlgebra R G) →ₐ[R] R)
    {b b' : Subalgebra.center R (MonoidAlgebra R G)} (hb : IsBlockIdempotent b)
    (hb' : IsBlockIdempotent b') (h : ψ b = 1) (h' : ψ b' = 1) : b = b' :=
  hb.eq_of_commute_of_mul_ne_zero hb' (Commute.all _ _) fun h0 ↦ by
    have := congrArg ψ h0
    rw [map_mul, h, h', mul_one, map_zero] at this
    exact hb.ne_zero (by rw [← one_smul R b, this, zero_smul])

/-- **Every character of the centre belongs to exactly one block.** Over a field `k` and for a
finite group `G`, a `k`-algebra homomorphism `ψ : Z(k[G]) → k` takes the value `1` at exactly one
block idempotent: the values of `ψ` at a complete family of block idempotents are `0` or `1` and
sum to `1`. -/
theorem existsUnique_isBlockIdempotent_apply_eq_one {k G : Type*} [Field k] [Monoid G] [Finite G]
    (ψ : Subalgebra.center k (MonoidAlgebra k G) →ₐ[k] k) :
    ∃! b : Subalgebra.center k (MonoidAlgebra k G), IsBlockIdempotent b ∧ ψ b = 1 := by
  obtain ⟨n, e, he, hep⟩ := exists_completeOrthogonalIdempotents_isBlockIdempotent k G
  obtain ⟨i, hi⟩ : ∃ i, ψ (e i) ≠ 0 := by
    by_contra! h
    have := congrArg ψ he.complete
    simp [map_sum, h] at this
  have h1 : ψ (e i) = 1 := ((he.idem i).map ψ).eq_zero_or_one.resolve_left hi
  exact ⟨e i, ⟨hep i, h1⟩, fun b hb ↦ hb.1.eq_of_apply_eq_one ψ (hep i) hb.2 h1⟩

variable (k G : Type*) [Field k] [Monoid G] [Finite G]

/-- The idempotent of the **principal block** `B₀(G)` of `k[G]`: the unique block idempotent
whose augmentation is `1`. -/
def principalBlockIdempotent : Subalgebra.center k (MonoidAlgebra k G) :=
  (existsUnique_isBlockIdempotent_apply_eq_one (centerAugmentation k G)).exists.choose

/-- The principal block idempotent is a block idempotent. -/
theorem isBlockIdempotent_principalBlockIdempotent :
    IsBlockIdempotent (principalBlockIdempotent k G) :=
  (existsUnique_isBlockIdempotent_apply_eq_one (centerAugmentation k G)).exists.choose_spec.1

/-- The principal block idempotent has augmentation `1`. -/
theorem centerAugmentation_principalBlockIdempotent :
    centerAugmentation k G (principalBlockIdempotent k G) = 1 :=
  (existsUnique_isBlockIdempotent_apply_eq_one (centerAugmentation k G)).exists.choose_spec.2

/-- The principal block idempotent has augmentation `1`, as an element of `k[G]`. -/
@[simp]
theorem augmentation_principalBlockIdempotent :
    augmentation k G (principalBlockIdempotent k G : MonoidAlgebra k G) = 1 := by
  rw [← centerAugmentation_apply, centerAugmentation_principalBlockIdempotent]

variable {k G}

/-- A central idempotent kills the principal block exactly when its augmentation is `0`. -/
theorem principalBlockIdempotent_mul_eq_zero_iff {f : Subalgebra.center k (MonoidAlgebra k G)}
    (hf : IsIdempotentElem f) :
    principalBlockIdempotent k G * f = 0 ↔ centerAugmentation k G f = 0 := by
  have hε : centerAugmentation k G (principalBlockIdempotent k G * f) =
      centerAugmentation k G f := by
    rw [map_mul, centerAugmentation_principalBlockIdempotent, one_mul]
  refine ⟨fun h ↦ by rw [← hε, h, map_zero], fun h ↦ ?_⟩
  refine ((isBlockIdempotent_principalBlockIdempotent k G).mul_eq_zero_or_eq_of_commute hf
    (Commute.all _ _)).resolve_right fun h' ↦ ?_
  rw [h', centerAugmentation_principalBlockIdempotent] at hε
  exact one_ne_zero (hε.trans h)

/-- A central idempotent lies above the principal block idempotent exactly when its augmentation is
nonzero. -/
theorem principalBlockIdempotent_mul_eq_left_iff {f : Subalgebra.center k (MonoidAlgebra k G)}
    (hf : IsIdempotentElem f) :
    principalBlockIdempotent k G * f = principalBlockIdempotent k G ↔
      centerAugmentation k G f ≠ 0 := by
  have he := isBlockIdempotent_principalBlockIdempotent k G
  rw [Ne, ← principalBlockIdempotent_mul_eq_zero_iff hf]
  exact ⟨fun h h0 ↦ he.ne_zero (h.symm.trans h0),
    (he.mul_eq_zero_or_eq_of_commute hf (Commute.all _ _)).resolve_left⟩

/-- A block idempotent is the principal block idempotent exactly when its augmentation is
nonzero. -/
theorem IsBlockIdempotent.eq_principalBlockIdempotent_iff
    {b : Subalgebra.center k (MonoidAlgebra k G)} (hb : IsBlockIdempotent b) :
    b = principalBlockIdempotent k G ↔ centerAugmentation k G b ≠ 0 := by
  refine ⟨fun h ↦ by rw [h, centerAugmentation_principalBlockIdempotent]; exact one_ne_zero,
    fun h ↦ ?_⟩
  exact hb.eq_of_apply_eq_one _ (isBlockIdempotent_principalBlockIdempotent k G)
    ((centerAugmentation_eq_zero_or_one hb.isIdempotentElem).resolve_left h)
    (centerAugmentation_principalBlockIdempotent k G)

/-- **Transport of the principal block along a group isomorphism.** The isomorphism of centres
induced by `σ : G ≃* G'` carries the principal block idempotent of `k[G]` to that of `k[G']`. -/
@[simp]
theorem centerCongr_domCongr_principalBlockIdempotent {G' : Type*} [Monoid G'] [Finite G']
    (σ : G ≃* G') :
    Subalgebra.centerCongr (MonoidAlgebra.domCongr k k σ) (principalBlockIdempotent k G) =
      principalBlockIdempotent k G' := by
  refine ((isBlockIdempotent_principalBlockIdempotent k G).domCongr
    σ).eq_principalBlockIdempotent_iff.2 ?_
  have hcoe : (Subalgebra.centerCongr (MonoidAlgebra.domCongr k k σ)
      (principalBlockIdempotent k G) : MonoidAlgebra k G') =
        MonoidAlgebra.domCongr k k σ (principalBlockIdempotent k G : MonoidAlgebra k G) :=
    Subalgebra.centerCongr_apply_coe _ _
  rw [centerAugmentation_apply, hcoe, domCongr_eq_mapDomainRingHom, ← RingHom.comp_apply,
    augmentation_comp_mapDomainRingHom, augmentation_principalBlockIdempotent]
  exact one_ne_zero

/-- Every block idempotent other than the principal one has augmentation `0`. -/
theorem IsBlockIdempotent.centerAugmentation_eq_zero
    {b : Subalgebra.center k (MonoidAlgebra k G)} (hb : IsBlockIdempotent b)
    (hne : b ≠ principalBlockIdempotent k G) : centerAugmentation k G b = 0 := by
  by_contra h
  exact hne (hb.eq_principalBlockIdempotent_iff.mpr h)

/-- **The trivial module lies in the principal block**: the principal block idempotent acts on
the trivial representation as the identity. -/
theorem asAlgebraHom_trivial_principalBlockIdempotent :
    (Representation.trivial k G k).asAlgebraHom (principalBlockIdempotent k G) = 1 := by
  rw [Representation.asAlgebraHom_trivial, augmentation_principalBlockIdempotent, one_smul]

/-- Every block idempotent other than the principal one acts on the trivial representation as
`0`. -/
theorem IsBlockIdempotent.asAlgebraHom_trivial_eq_zero
    {b : Subalgebra.center k (MonoidAlgebra k G)} (hb : IsBlockIdempotent b)
    (hne : b ≠ principalBlockIdempotent k G) :
    (Representation.trivial k G k).asAlgebraHom b = 0 := by
  rw [Representation.asAlgebraHom_trivial, ← centerAugmentation_apply,
    hb.centerAugmentation_eq_zero hne, zero_smul]

/-- **The principal block of the trivial group** is `1`: for a group with one element the
augmentation is injective. -/
theorem principalBlockIdempotent_eq_one_of_subsingleton [Subsingleton G] :
    principalBlockIdempotent k G = 1 := by
  have h : augmentation k G = (uniqueRingEquiv (R := k) G).toRingHom :=
    ringHom_ext (by simp) fun g ↦ by simp [Subsingleton.elim g 1]
  refine Subtype.ext ((uniqueRingEquiv G).injective ?_)
  simpa using (RingHom.congr_fun h (principalBlockIdempotent k G)).symm

section Average

variable {k G : Type*} [Field k] [Group G] [Fintype G] [Invertible (Fintype.card G : k)]

variable (k G) in
/-- **The principal block when `|G|` is invertible**: the principal block idempotent of `k[G]` is
the averaging idempotent `|G|⁻¹ ∑ g`. -/
theorem coe_principalBlockIdempotent_eq_average :
    (principalBlockIdempotent k G : MonoidAlgebra k G) = GroupAlgebra.average k G := by
  let a : Subalgebra.center k (MonoidAlgebra k G) := ⟨_, GroupAlgebra.average_mem_center⟩
  have ha : IsBlockIdempotent a := by
    refine isPrimitiveIdempotent_of_eq_zero_or_eq
      (Subtype.ext (by rw [Subalgebra.coe_mul]; exact GroupAlgebra.isIdempotentElem_average k G))
      (fun h ↦ ?_) fun f hf h _ ↦ ?_
    · simpa [a] using congrArg (augmentation k G ∘ Subtype.val) h
    · have hf' : (f : MonoidAlgebra k G) = augmentation k G f • GroupAlgebra.average k G := by
        rw [← GroupAlgebra.average_mul]
        simpa [a, Subalgebra.coe_mul] using congrArg Subtype.val h.symm
      rcases centerAugmentation_eq_zero_or_one hf with h0 | h1
      · exact Or.inl (Subtype.ext (by
          rw [hf', ← centerAugmentation_apply, h0, zero_smul, ZeroMemClass.coe_zero]))
      · exact Or.inr (Subtype.ext (by rw [hf', ← centerAugmentation_apply, h1, one_smul]))
  exact congrArg Subtype.val (ha.eq_principalBlockIdempotent_iff.mpr (by simp [a])).symm

end Average

/-- For a finite subgroup `N` of order nonzero in `k`, the image in `k[G]` of the principal block
idempotent of `k[N]` is `e_N = |N|⁻¹ ∑_{n ∈ N} n`. -/
theorem mapDomain_subtype_principalBlockIdempotent {k G : Type*} [Field k] [Group G]
    {N : Subgroup G} [Fintype N] (hk : (Nat.card N : k) ≠ 0) :
    mapDomain N.subtype (principalBlockIdempotent k N : MonoidAlgebra k N) =
      groupAlgebraSubgroupAverage k N := by
  classical
  let : Invertible (Fintype.card N : k) :=
    invertibleOfNonzero (by rwa [← Nat.card_eq_fintype_card])
  rw [coe_principalBlockIdempotent_eq_average]
  ext g
  by_cases hg : g ∈ N
  · lift g to N using hg
    simp [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  · simp [hg, Finsupp.mapDomain_of_notMem_range]

end TauCeti
