/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Isotypic.MultiplicityPairing
import Mathlib.SetTheory.Cardinal.Order

/-!
# Paired families of constituents

Let `ρ` be a semisimple finite-dimensional representation of a group `G`, and `Φ` a nondegenerate
form on its space with `Φ (ρ g v) (ρ (τ g) v') = Φ v v'` for an automorphism `τ` of `G`. By
Schur's lemma, `Φ` pairs the isotypic component of each irreducible constituent of `ρ` with that
of exactly one constituent. If `Φ` satisfies a sign condition `Φ v u = b * Φ u (ρ t v)`, for
instance if it is symmetric or alternating, this correspondence is an involution on the
constituents. Its fixed points are the self-paired constituents, and the other constituents fall
into pairs.

`Representation.IsPairedFamily` records such a list of constituents, indexed by `I ⊕ K ⊕ K`: the
type `I` indexes the self-paired constituents, and the two copies of `K` index the first and
second members of the pairs. `Representation.exists_isPairedFamily` proves that such a list exists.

## Main definitions

* `Representation.IsPairedFamily`: a family of representations listing the constituents of `ρ`,
  with their pairings.

## Main results

* `Representation.IsPairedFamily.multiplicityPairing_self_nondegenerate` and
  `Representation.IsPairedFamily.multiplicityPairing_swap_nondegenerate`: the induced pairings of
  multiplicity spaces are nondegenerate.
* `Representation.exists_finite_representatives`: finitely many irreducible subrepresentations
  represent all irreducible subrepresentations up to equivalence.
* `Representation.exists_isPairedFamily`: the existence of paired families.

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

variable [ρ.IsSemisimpleRepresentation] {σ : ∀ x, Representation k G (W x)}
  {β : ∀ i, W (.inl i) →ₗ[k] W (.inl i) →ₗ[k] k}
  {β' : ∀ l, W (.inr (.inl l)) →ₗ[k] W (.inr (.inr l)) →ₗ[k] k}

/-- The form induced by a nondegenerate `τ`-invariant form `Φ` on the multiplicity space of a
self-paired constituent is nondegenerate. -/
theorem IsPairedFamily.multiplicityPairing_self_nondegenerate (hF : IsPairedFamily τ ρ σ β β')
    (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v') (hΦnd : Φ.Nondegenerate) (i : I) :
    (multiplicityPairing ρ ρ (σ (.inl i)) (σ (.inl i)) Φ (β i)).Nondegenerate :=
  have := (hF.isAbsolutelyIrreducible (.inl i)).finiteDimensional
  multiplicityPairing_nondegenerate hΦ hΦnd (hF.isAbsolutelyIrreducible _).isIrreducible
    (hF.self_apply_apply i) (hF.self_nondegenerate i)

/-- The pairing induced by a nondegenerate `τ`-invariant form `Φ` between the multiplicity spaces
of two constituents exchanged with each other is nondegenerate. -/
theorem IsPairedFamily.multiplicityPairing_swap_nondegenerate (hF : IsPairedFamily τ ρ σ β β')
    (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v') (hΦnd : Φ.Nondegenerate) (l : K) :
    (multiplicityPairing ρ ρ (σ (.inr (.inl l))) (σ (.inr (.inr l))) Φ (β' l)).Nondegenerate :=
  have := (hF.isAbsolutelyIrreducible (.inr (.inr l))).finiteDimensional
  multiplicityPairing_nondegenerate hΦ hΦnd (hF.isAbsolutelyIrreducible _).isIrreducible
    (hF.swap_apply_apply l) (hF.swap_nondegenerate l)

end Structure

/-! ### Existence -/

/-- An involution `s` of a linearly ordered type splits it into the fixed points, the elements `x`
with `x < s x`, and the images of the latter. -/
private theorem bijective_sumElim_of_involutive {ι : Type*} [LinearOrder ι] {s : ι → ι}
    (hs : Function.Involutive s) :
    Function.Bijective (Sum.elim Subtype.val (Sum.elim Subtype.val fun x ↦ s x) :
      {x // s x = x} ⊕ {x // x < s x} ⊕ {x // x < s x} → ι) := by
  constructor
  · rintro (⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩ | ⟨y, hy⟩) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    all_goals first
      | (subst h; first | rfl | (rw [hs] at *; order) | order)
      | (obtain rfl := hs.injective h; rfl)
  · intro x
    obtain hx | hx | hx := lt_trichotomy (s x) x
    · exact ⟨.inr (.inr ⟨s x, by rwa [hs]⟩), hs x⟩
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩
    · exact ⟨.inr (.inl ⟨x, hx⟩), rfl⟩

/-- A finite-dimensional representation has a finite family of irreducible subrepresentations
representing each equivalence class of irreducible subrepresentations exactly once. -/
theorem exists_finite_representatives {k G : Type*} {V : Type u} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) [FiniteDimensional k V] :
    ∃ (ι : Type u) (_ : Finite ι) (σ : ι → Subrepresentation ρ),
      (∀ i, (σ i).toRepresentation.IsIrreducible) ∧
      (∀ i j, Nonempty ((σ i).toRepresentation.Equiv (σ j).toRepresentation) → i = j) ∧
      ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
        ∃ i, Nonempty (U.toRepresentation.Equiv (σ i).toRepresentation) := by
  let r : Setoid {U : Subrepresentation ρ // U.toRepresentation.IsIrreducible} :=
    { r U U' := Nonempty (U.val.toRepresentation.Equiv U'.val.toRepresentation)
      iseqv := ⟨fun U ↦ ⟨.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ ↦ ⟨e.trans e'⟩⟩ }
  have hirr (q : Quotient r) : q.out.val.toRepresentation.IsIrreducible := q.out.property
  have hinj (q q' : Quotient r)
      (h : Nonempty (q.out.val.toRepresentation.Equiv q'.out.val.toRepresentation)) : q = q' :=
    Quotient.out_equiv_out.1 h
  refine ⟨Quotient r, ?_, fun q ↦ q.out, hirr, hinj, fun U hU ↦
    ⟨⟦⟨U, hU⟩⟧, r.symm (Quotient.mk_out (s := r) ⟨U, hU⟩)⟩⟩
  refine WellFoundedGT.finite_of_iSupIndep (iSupIndep_isotypicComponent (ρ := ρ) hinj) fun q h ↦ ?_
  have := (hirr q).nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : q.out.val.toSubmodule)
  have hmem : (w : V) ∈ ρ.isotypicComponent q.out.val.toRepresentation :=
    by simpa using apply_mem_isotypicComponent q.out.val.subtype w
  rw [h, Submodule.mem_bot] at hmem
  exact hw (Subtype.ext hmem)

/-- An irreducible subrepresentation of `ρ` has nonzero multiplicity space: it contains the
inclusion. -/
private theorem nontrivial_intertwiningMap_of_isIrreducible {U : Subrepresentation ρ}
    (hU : U.toRepresentation.IsIrreducible) :
    Nontrivial (IntertwiningMap U.toRepresentation ρ) := by
  have := hU.nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : U.toSubmodule)
  exact nontrivial_of_ne U.subtype 0 fun h ↦
    hw (Subtype.ext (by simpa using DFunLike.congr_fun h w))

/-- A constituent of `ρ` whose isotypic component is not orthogonal to that of another one is
paired with it. -/
private theorem exists_pairing_of_apply_ne_zero {W W' : Type*} [AddCommGroup W] [Module k W]
    [AddCommGroup W'] [Module k W'] {σ : Representation k G W} {σ' : Representation k G W'}
    (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v') (hσ : σ.IsIrreducible)
    (hσ' : σ'.IsIrreducible)
    (h : ∃ (f : IntertwiningMap σ ρ) (f' : IntertwiningMap σ' ρ) (w : W) (w' : W'),
      Φ (f w) (f' w') ≠ 0) :
    ∃ γ : W →ₗ[k] W' →ₗ[k] k, (∀ g w w', γ (σ g w) (σ' (τ g) w') = γ w w') ∧ γ.Nondegenerate := by
  obtain ⟨f, f', w, w', h⟩ := h
  have hγ (g : G) (w : W) (w' : W') : Φ.compl₁₂ f.toLinearMap f'.toLinearMap (σ g w) (σ' (τ g) w') =
      Φ.compl₁₂ f.toLinearMap f'.toLinearMap w w' := by
    simp [f.isIntertwining, f'.isIntertwining, hΦ]
  exact ⟨_, hγ, hσ.nondegenerate_of_ne_zero hσ' hγ fun h0 ↦ h (LinearMap.congr_fun₂ h0 w w')⟩

/-- **Existence of paired families.** Let `ρ` be a semisimple finite-dimensional representation
whose irreducible subrepresentations are absolutely irreducible, as is automatic over an
algebraically closed field. If `Φ` is a nondegenerate `τ`-invariant form on `ρ` with the sign
condition `Φ v u = b * Φ u (ρ t v)`, the constituents of `ρ` can be listed as a paired family of
subrepresentations with finite index types. -/
theorem exists_isPairedFamily [FiniteDimensional k V] [ρ.IsSemisimpleRepresentation]
    (habs : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      U.toRepresentation.IsAbsolutelyIrreducible)
    (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v') (hΦnd : Φ.Nondegenerate) {b : k} {t : G}
    (hs : ∀ u v, Φ v u = b * Φ u (ρ t v)) :
    ∃ (I K : Type u) (_ : Finite I) (_ : Finite K) (σ : I ⊕ K ⊕ K → Subrepresentation ρ)
      (β : ∀ i, (σ (.inl i)).toSubmodule →ₗ[k] (σ (.inl i)).toSubmodule →ₗ[k] k)
      (β' : ∀ l, (σ (.inr (.inl l))).toSubmodule →ₗ[k] (σ (.inr (.inr l))).toSubmodule →ₗ[k] k),
      IsPairedFamily τ ρ (fun x ↦ (σ x).toRepresentation) β β' := by
  obtain ⟨ι, hι, σ, hirr, hσσ, hρ⟩ := ρ.exists_finite_representatives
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
  have hPuniq {x y z} (hy : P x y) (hz : P x z) : z = y := by
    obtain ⟨γ, hγ, hγn⟩ := exists_pairing_of_apply_ne_zero hΦ (hirr x) (hirr y) hy
    obtain ⟨f, f', w, w', h⟩ := hz
    by_contra hzy
    exact h (apply_apply_eq_zero_of_ne_right hΦ hirr hσσ hγ hγn hzy f f' w w')
  choose s hPs using hP
  have hinv : Function.Involutive s := fun x ↦ hPuniq (hPsymm (hPs x)) (hPs (s x))
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let c : {x // s x = x} ⊕ {x // x < s x} ⊕ {x // x < s x} → ι :=
    Sum.elim Subtype.val (Sum.elim Subtype.val fun x ↦ s x)
  have hbij : Function.Bijective c := bijective_sumElim_of_involutive hinv
  have hpair {x y} (h : P x y) := exists_pairing_of_apply_ne_zero hΦ (hirr x) (hirr y) h
  choose β hβ using fun i : {x // s x = x} ↦ hpair (y := i.val) (i.property ▸ hPs i.val)
  choose β' hβ' using fun l : {x // x < s x} ↦ hpair (hPs l.val)
  refine ⟨{x // s x = x}, {x // x < s x}, inferInstance, inferInstance,
    fun x ↦ σ (c x), β, β',
    ⟨fun x ↦ habs _ (hirr _), fun x y h ↦ hbij.injective (hσσ _ _ h), fun U hU ↦ ?_,
      fun x ↦ nontrivial_intertwiningMap_of_isIrreducible (hirr _), fun i ↦ (hβ i).1,
      fun i ↦ (hβ i).2, fun l ↦ (hβ' l).1, fun l ↦ (hβ' l).2, fun l ↦ hpair (hPsymm (hPs l.val))⟩⟩
  obtain ⟨i, hi⟩ := hρ U hU
  obtain ⟨x, rfl⟩ := hbij.surjective i
  exact ⟨x, hi⟩

end Representation
