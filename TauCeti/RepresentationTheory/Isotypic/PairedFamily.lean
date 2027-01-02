/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Isotypic
public import TauCeti.RepresentationTheory.Isotypic.MultiplicityPairing
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import TauCeti.Order.Involutive
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.InvariantForm.Twisted
import TauCeti.RepresentationTheory.Isotypic

/-!
# Paired families of constituents

Let `ρ` be a semisimple representation of a group `G`, and `Φ` a nondegenerate form on its space
with `Φ (ρ g v) (ρ (τ g) v') = Φ v v'` for an automorphism `τ` of `G`. Assume that the irreducible
subrepresentations of `ρ` are absolutely irreducible, as is automatic for finite-dimensional `ρ`
over an algebraically closed field. By Schur's lemma, `Φ` pairs the isotypic component of each
irreducible constituent of `ρ` with that of exactly one constituent. If `Φ` satisfies a sign
condition `Φ v u = b * Φ u (ρ t v)`, for instance if it is symmetric or alternating, this
correspondence is an involution on the constituents. Its fixed points are the self-paired
constituents, and the other constituents fall into pairs.

`Representation.IsPairedFamily` records such a list of constituents, indexed by `I ⊕ K ⊕ K`: the
type `I` indexes the self-paired constituents, and the two copies of `K` index the first and
second members of the pairs. `Representation.exists_isPairedFamily` proves that such a list exists
under these assumptions. The index types are finite if `ρ` has finitely many isotypic components,
for instance if it is finite-dimensional (`Representation.IsPairedFamily.finite`).

## Main definitions

* `Representation.IsPairedFamily`: a family of representations listing the constituents of `ρ`,
  with their pairings.

## Main results

* `Representation.IsPairedFamily.multiplicityPairing_self_nondegenerate` and
  `Representation.IsPairedFamily.multiplicityPairing_swap_nondegenerate`: for a paired family of a
  semisimple `ρ`, the pairings of multiplicity spaces induced by a nondegenerate `τ`-invariant form
  are nondegenerate.
* `Representation.IsPairedFamily.bijective_flip_multiplicityPairing_swap`: for finite multiplicity,
  such a pairing identifies the second multiplicity space of an exchanged pair with the dual of the
  first.
* `Representation.IsPairedFamily.finite`: a paired family for a representation with finitely many
  isotypic components is finite.
* `Representation.exists_isPairedFamily`: the existence of paired families, for a semisimple `ρ`
  whose irreducible subrepresentations are absolutely irreducible and a nondegenerate `τ`-invariant
  form with the sign condition.

## References

* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012), §4.
-/

public section

universe u

namespace Representation

variable {k G : Type*} {V : Type u} [Field k] [Group G] [AddCommGroup V] [Module k V] {τ : G ≃* G}
  {ρ : Representation k G V} {Φ : LinearMap.BilinForm k V}

section Structure

variable {I K : Type*} {W : I ⊕ K ⊕ K → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module k (W x)]

/-- A family `σ` of representations indexed by `I ⊕ K ⊕ K` is a **paired family of constituents**
of `ρ`, for an automorphism `τ` of the group and pairings `β` and `β'`, if

* the `σ x` are absolutely irreducible and pairwise inequivalent, each of them occurs in `ρ`, and
  every irreducible subrepresentation of `ρ` is equivalent to one of them;
* for `i` in `I`, the form `β i` is a nondegenerate `τ`-invariant pairing of `σ i` with itself;
* for `l` in `K`, the form `β' l` is a nondegenerate `τ`-invariant pairing of the representation
  indexed by `l` in the first copy of `K` with that indexed by `l` in the second copy, and there
  is also a nondegenerate `τ`-invariant pairing of the second with the first. The transpose of
  `β' l` is only `τ⁻¹`-invariant, so this last condition does not follow from the others. -/
structure IsPairedFamily (τ : G ≃* G) (ρ : Representation k G V)
    (σ : ∀ x, Representation k G (W x)) (β : ∀ i, W (.inl i) →ₗ[k] W (.inl i) →ₗ[k] k)
    (β' : ∀ l, W (.inr (.inl l)) →ₗ[k] W (.inr (.inr l)) →ₗ[k] k) : Prop where
  /-- The members of the family are absolutely irreducible. -/
  isAbsolutelyIrreducible (x) : (σ x).IsAbsolutelyIrreducible
  /-- The members of the family are pairwise inequivalent. -/
  eq_of_nonempty_equiv (x y) : Nonempty ((σ x).Equiv (σ y)) → x = y
  /-- Every irreducible subrepresentation of `ρ` is equivalent to a member of the family. -/
  exists_nonempty_equiv (U : Subrepresentation ρ) : U.toRepresentation.IsIrreducible →
    ∃ x, Nonempty (U.toRepresentation.Equiv (σ x))
  /-- Every member of the family occurs in `ρ`. -/
  nontrivial_intertwiningMap (x) : Nontrivial (IntertwiningMap (σ x) ρ)
  /-- The pairing of a self-paired member is `τ`-invariant. -/
  self_apply_apply (i g w w') : β i (σ _ g w) (σ _ (τ g) w') = β i w w'
  /-- The pairing of a self-paired member is nondegenerate. -/
  self_nondegenerate (i) : (β i).Nondegenerate
  /-- The pairing of two members exchanged with each other is `τ`-invariant. -/
  swap_apply_apply (l g w w') : β' l (σ _ g w) (σ _ (τ g) w') = β' l w w'
  /-- The pairing of two members exchanged with each other is nondegenerate. -/
  swap_nondegenerate (l) : (β' l).Nondegenerate
  /-- Two members exchanged with each other are also paired in the reverse order. -/
  exists_swap_reverse (l) : ∃ γ : W (.inr (.inr l)) →ₗ[k] W (.inr (.inl l)) →ₗ[k] k,
    (∀ g w' w, γ (σ _ g w') (σ _ (τ g) w) = γ w' w) ∧ γ.Nondegenerate

variable {σ : ∀ x, Representation k G (W x)} {β : ∀ i, W (.inl i) →ₗ[k] W (.inl i) →ₗ[k] k}
  {β' : ∀ l, W (.inr (.inl l)) →ₗ[k] W (.inr (.inr l)) →ₗ[k] k}

open scoped MonoidAlgebra in
/-- A paired family of constituents of `ρ` is finite if the `k[G]`-module of `ρ` has finitely many
isotypic components, for instance if `ρ` is finite-dimensional. -/
theorem IsPairedFamily.finite [Finite (isotypicComponents k[G] ρ.asModule)]
    (hF : IsPairedFamily τ ρ σ β β') : Finite (I ⊕ K ⊕ K) := by
  have (x : I ⊕ K ⊕ K) : IsSimpleModule k[G] (σ x).asModule :=
    (irreducible_iff_isSimpleModule_asModule _).1 (hF.isAbsolutelyIrreducible x).isIrreducible
  refine Set.finite_univ_iff.1 <| (TauCeti.finite_setOf_nontrivial_linearMap k[G] ρ.asModule
    (fun x ↦ (σ x).asModule) fun x y h ↦ hF.eq_of_nonempty_equiv x y
      (TauCeti.Representation.nonempty_equiv_iff.2 h)).subset fun x _ ↦ ?_
  have := hF.nontrivial_intertwiningMap x
  exact (IntertwiningMap.equivLinearMapAsModule (σ x) ρ).symm.toEquiv.nontrivial

variable [ρ.IsSemisimpleRepresentation]

/-- The form induced by a nondegenerate `τ`-invariant form `Φ` on the multiplicity space of a
self-paired constituent of a semisimple `ρ` is nondegenerate. -/
theorem IsPairedFamily.multiplicityPairing_self_nondegenerate (hF : IsPairedFamily τ ρ σ β β')
    (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v') (hΦnd : Φ.Nondegenerate) (i : I) :
    (multiplicityPairing ρ ρ (σ (.inl i)) (σ (.inl i)) Φ (β i)).Nondegenerate :=
  have := (hF.isAbsolutelyIrreducible (.inl i)).finiteDimensional
  multiplicityPairing_nondegenerate hΦ hΦnd (hF.isAbsolutelyIrreducible _).isIrreducible
    (hF.self_apply_apply i) (hF.self_nondegenerate i)

/-- The pairing induced by a nondegenerate `τ`-invariant form `Φ` between the multiplicity spaces
of two constituents of a semisimple `ρ` exchanged with each other is nondegenerate. -/
theorem IsPairedFamily.multiplicityPairing_swap_nondegenerate (hF : IsPairedFamily τ ρ σ β β')
    (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v') (hΦnd : Φ.Nondegenerate) (l : K) :
    (multiplicityPairing ρ ρ (σ (.inr (.inl l))) (σ (.inr (.inr l))) Φ (β' l)).Nondegenerate :=
  have := (hF.isAbsolutelyIrreducible (.inr (.inr l))).finiteDimensional
  multiplicityPairing_nondegenerate hΦ hΦnd (hF.isAbsolutelyIrreducible _).isIrreducible
    (hF.swap_apply_apply l) (hF.swap_nondegenerate l)

/-- For two constituents of a semisimple `ρ` exchanged with each other, if the first occurs with
finite multiplicity, the pairing of multiplicity spaces induced by a nondegenerate `τ`-invariant
form `Φ` identifies the second multiplicity space with the dual of the first. -/
theorem IsPairedFamily.bijective_flip_multiplicityPairing_swap (hF : IsPairedFamily τ ρ σ β β')
    (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v') (hΦnd : Φ.Nondegenerate) (l : K)
    [FiniteDimensional k (IntertwiningMap (σ (.inr (.inl l))) ρ)] :
    Function.Bijective
      (multiplicityPairing ρ ρ (σ (.inr (.inl l))) (σ (.inr (.inr l))) Φ (β' l)).flip :=
  have hnd := hF.multiplicityPairing_swap_nondegenerate hΦ hΦnd l
  (LinearMap.IsPerfPair.of_injective hnd.1.injective hnd.2.flip_injective).bijective_right

end Structure

/-! ### Existence -/

/-- **Existence of paired families.** Let `ρ` be a semisimple representation whose irreducible
subrepresentations are absolutely irreducible, as is automatic for finite-dimensional `ρ` over an
algebraically closed field. If `Φ` is a nondegenerate `τ`-invariant form on `ρ` with the sign
condition `Φ v u = b * Φ u (ρ t v)`, the constituents of `ρ` can be listed as a paired family of
subrepresentations. Its index types are finite if `ρ` has finitely many isotypic components, by
`Representation.IsPairedFamily.finite`. -/
theorem exists_isPairedFamily [ρ.IsSemisimpleRepresentation]
    (habs : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      U.toRepresentation.IsAbsolutelyIrreducible)
    (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v') (hΦnd : Φ.Nondegenerate) {b : k} {t : G}
    (hs : ∀ u v, Φ v u = b * Φ u (ρ t v)) :
    ∃ (I K : Type u) (σ : I ⊕ K ⊕ K → Subrepresentation ρ)
      (β : ∀ i, (σ (.inl i)).toSubmodule →ₗ[k] (σ (.inl i)).toSubmodule →ₗ[k] k)
      (β' : ∀ l, (σ (.inr (.inl l))).toSubmodule →ₗ[k] (σ (.inr (.inr l))).toSubmodule →ₗ[k] k),
      IsPairedFamily τ ρ (fun x ↦ (σ x).toRepresentation) β β' := by
  have h := ρ.exists_representatives
  -- Forget the inclusion order of the isotypic components; the proof uses a well-order instead.
  generalize ↥(isotypicComponents (MonoidAlgebra k G) ρ.asModule) = ι at h
  obtain ⟨σ, hirr, hσσ, hρ⟩ := h
  let P (x y : ι) : Prop := ∃ (f : IntertwiningMap (σ x).toRepresentation ρ)
    (f' : IntertwiningMap (σ y).toRepresentation ρ) (w : _) (w' : _), Φ (f w) (f' w') ≠ 0
  -- Every constituent is paired with a unique one, and this relation is symmetric.
  have hP (x) : ∃ y, P x y := by
    have := (hirr x).nontrivial
    obtain ⟨w, hw⟩ := exists_ne (0 : (σ x).toSubmodule)
    by_contra! h
    refine hw (Subtype.ext (hΦnd.1 _ fun v ↦ LinearMap.congr_fun (linearMap_ext_of_forall_apply hρ
      (S := Φ w) (T := 0) fun y f' w' ↦ ?_) v))
    by_contra h0
    exact h y ⟨(σ x).subtype, f', w, w', by simpa using h0⟩
  have hPsymm {x y} : P x y → P y x := fun ⟨f, f', w, w', h⟩ ↦
    ⟨f', f, w', (σ x).toRepresentation t w, fun h0 ↦ h (by
      rw [hs, ← f.isIntertwining, h0, mul_zero])⟩
  have hPuniq {x y z} : P x y → P x z → z = y := by
    rintro ⟨_, _, _, _, hy⟩ ⟨f, f', w, w', h⟩
    obtain ⟨γ, hγ, hγn⟩ := exists_nondegenerate_of_apply_ne_zero hΦ (hirr x) (hirr y) hy
    by_contra hzy
    have : IsEmpty ((σ z).toRepresentation.Equiv (σ y).toRepresentation) :=
      not_nonempty_iff.1 fun e ↦ hzy (hσσ z y e)
    have := (habs _ (hirr y)).finiteDimensional
    have hp : γ.IsPerfPair := .of_injective' hγn.1.injective hγn.2.flip_injective
    have := hirr y
    have := hirr z
    exact h (apply_apply_eq_zero_of_isEmpty_equiv_right hΦ hp.bijective_right hγ f f' w w')
  choose s hPs using hP
  have hinv : Function.Involutive s := fun x ↦ hPuniq (hPsymm (hPs x)) (hPs (s x))
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let c : {x // s x = x} ⊕ {x // x < s x} ⊕ {x // x < s x} → ι :=
    Sum.elim Subtype.val (Sum.elim Subtype.val fun x ↦ s x)
  have hbij : Function.Bijective c := hinv.bijective_sumElim
  have hpair {x y} : P x y → _ := fun ⟨_, _, _, _, h⟩ ↦
    exists_nondegenerate_of_apply_ne_zero hΦ (hirr x) (hirr y) h
  have hocc (x) : Nontrivial (IntertwiningMap (σ (c x)).toRepresentation ρ) :=
    have := (hirr (c x)).nontrivial
    (σ (c x)).nontrivial_intertwiningMap
  choose β hβ using fun i : {x // s x = x} ↦ hpair (y := i.val) (i.property ▸ hPs i.val)
  choose β' hβ' using fun l : {x // x < s x} ↦ hpair (hPs l.val)
  refine ⟨{x // s x = x}, {x // x < s x}, fun x ↦ σ (c x), β, β',
    ⟨fun x ↦ habs _ (hirr _), fun x y h ↦ hbij.injective (hσσ _ _ h), fun U hU ↦ ?_,
      hocc, fun i ↦ (hβ i).1, fun i ↦ (hβ i).2,
      fun l ↦ (hβ' l).1, fun l ↦ (hβ' l).2, fun l ↦ hpair (hPsymm (hPs l.val))⟩⟩
  obtain ⟨i, hi⟩ := hρ U hU
  obtain ⟨x, rfl⟩ := hbij.surjective i
  exact ⟨x, hi⟩

end Representation
