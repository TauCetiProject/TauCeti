/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import TauCeti.RingTheory.Invariant.Basic

/-!
# Galois automorphisms at a geometric point of an invariant extension

Let a finite group `G` act on a commutative ring `B` with invariant ring `A`, let `π : A → k` be a
map to a field and let `f : B → Ω` be a ring map to an extension field `Ω` of `k` that restricts to
`π` on `A`, for instance a *geometric point* of `B` over `π`, with `Ω` an algebraic closure of
`k`. A `k`-automorphism `σ` of `Ω` and an element `g` of `G` are *compatible* at `f` when
`f ∘ g = σ ∘ f`.

Every `σ` is compatible with some `g`, since `σ ∘ f` and `f` agree on `A`
(`TauCeti.Algebra.IsInvariant.exists_comp_eq_algEquiv_comp`). The converse fails in general: the
elements of `G` compatible with some `σ` lie in the decomposition group of the prime `ker f`. It
holds when the reduction of a polynomial `q` over `A` that splits in `B` has a Galois group
over `k` at least as large as `G` and `Ω` is normal over `k`
(`TauCeti.Algebra.IsInvariant.exists_algEquiv_comp_eq`). The roots of `q.map π` in `Ω` lie in the
image of `f`, since `q` splits over that image, so the action of `σ` on them is determined by a
compatible `g`, and choosing such a `g` for a lift of each element of the Galois group of the
reduction is injective. This is the comparison behind Hilbert's irreducibility
theorem for specializations of Galois extensions: for a specialization at which the Galois group
of a defining polynomial does not shrink, the decomposition group at the specialization is all of
`G`, and acts on the residue field through the whole Galois group of the specialized polynomial.

## Main results

* `TauCeti.Algebra.IsInvariant.exists_comp_eq_algEquiv_comp`: every `k`-automorphism of `Ω` is
  compatible with an element of `G`.
* `TauCeti.Algebra.IsInvariant.exists_algEquiv_comp_eq`: if `Ω` is normal over `k` and the
  reduction of a polynomial splitting in `B` has at least `#G` automorphisms, every element of `G`
  is compatible with a `k`-automorphism of `Ω`.

## References

* J. Neukirch, *Algebraic Number Theory*, Springer 1999, Chapter I, Proposition 9.4.
* J.-P. Serre, *Topics in Galois Theory*, Jones and Bartlett 1992, §3.3.
-/

public section

open Polynomial

namespace TauCeti.Algebra.IsInvariant

variable (A : Type*) {B : Type*} (G : Type*) [CommRing A] [CommRing B] [Algebra A B] [Group G]
  [Finite G] [MulSemiringAction G B] [Algebra.IsInvariant A B G]
  {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {π : A →+* k} {f : B →+* Ω}

/-- **Every automorphism of a geometric point comes from the group.** If `f : B → Ω` restricts to
`π` on `A`, then for every `k`-automorphism `σ` of `Ω` there is `g ∈ G` with `f ∘ g = σ ∘ f`. -/
theorem exists_comp_eq_algEquiv_comp (hf : f.comp (algebraMap A B) = (algebraMap k Ω).comp π)
    (σ : Ω ≃ₐ[k] Ω) :
    ∃ g : G, f.comp (MulSemiringAction.toRingHom G B g) = (σ : Ω →+* Ω).comp f :=
  exists_comp_eq_of_comp_algebraMap_eq A G f _ <| by
    rw [RingHom.comp_assoc, hf]
    ext a
    simp

/-- **Every group element is induced by an automorphism of a geometric point, when the reduction
of a polynomial has a large Galois group.** Let `f : B → Ω` restrict to `π` on `A`, with `Ω`
normal over `k`, and let `q` be a polynomial over `A` that splits in `B` and whose
reduction `q.map π` has at least `#G` automorphisms over `k`. Then for every `g ∈ G` there is a
`k`-automorphism `σ` of `Ω` with `f ∘ g = σ ∘ f`. -/
theorem exists_algEquiv_comp_eq [Normal k Ω]
    (hf : f.comp (algebraMap A B) = (algebraMap k Ω).comp π) {q : A[X]}
    (hqs : (q.map (algebraMap A B)).Splits) (hcard : Nat.card G ≤ Nat.card (q.map π).Gal)
    (g : G) :
    ∃ σ : Ω ≃ₐ[k] Ω, f.comp (MulSemiringAction.toRingHom G B g) = (σ : Ω →+* Ω).comp f := by
  -- `q` splits over the image of `f`, a domain, so the roots of `q.map π` in `Ω` lie in it
  have hR : ((q.map (algebraMap A B)).map f.rangeRestrict).map f.range.subtype =
      (q.map π).map (algebraMap k Ω) := by
    rw [map_map, map_map, map_map, ← hf]
    exact congrArg (q.map <| RingHom.comp · _) (RingHom.ext fun a ↦ f.coe_rangeRestrict a)
  have hsplit : Fact (((q.map π).map (algebraMap k Ω)).Splits) := ⟨hR ▸ (hqs.map _).map _⟩
  have hroots := hR ▸ (hqs.map f.rangeRestrict).roots_map_of_injective
    (i := f.range.subtype) Subtype.val_injective
  -- every element `γ` of the Galois group of `q.map π` lifts to some `σ γ`, compatible with `g' γ`
  choose σ hσ using Gal.restrict_surjective (q.map π) Ω
  choose g' hg' using fun γ ↦ exists_comp_eq_algEquiv_comp A G hf (σ γ)
  -- so `γ ↦ g' γ` is injective: `g' γ` determines the action of `σ γ` on the roots
  have hinj : Function.Injective g' := fun γ δ h ↦ by
    apply Gal.galActionHom_injective (q.map π) Ω
    ext ⟨x, hx⟩
    rw [← hσ γ, ← hσ δ, Gal.galActionHom_restrict, Gal.galActionHom_restrict]
    obtain ⟨hx0, hx⟩ := mem_rootSet'.mp hx
    obtain ⟨⟨_, b, rfl⟩, -, rfl⟩ := Multiset.mem_map.mp
      (hroots ▸ mem_roots'.mpr ⟨hx0, by rwa [IsRoot.def, eval_map_algebraMap]⟩)
    have hγ := RingHom.congr_fun (hg' γ) b
    have hδ := RingHom.congr_fun (hg' δ) b
    rw [RingHom.comp_apply, RingHom.comp_apply, h] at hγ
    exact hγ.symm.trans hδ
  obtain ⟨γ, rfl⟩ := (hinj.bijective_of_nat_card_le hcard).2 g
  exact ⟨σ γ, hg' γ⟩

end TauCeti.Algebra.IsInvariant
