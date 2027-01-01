/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.RepresentationTheory.Smooth.Category
import TauCeti.RepresentationTheory.Smooth.Abelian

/-!
# Irreducible representations and vectors fixed by a subgroup

Let `G` be a topological group, let `A` be a field and let `C` be a compact subgroup of `G` whose
pro-order is invertible in `A` (`TauCeti.HasUnitProOrder A C`), and let `τ` be a smooth
representation of `G` over `A`. As the averaging projector `e_C` (`Representation.smoothAverage`)
commutes with intertwining maps, the invariants `τ^C` control the maps from `τ` to irreducible
representations with nonzero `C`-invariants. In particular two irreducible representations are
equivalent if they receive maps from the same `τ` which are injective on `τ^C ≠ 0`.

If a functor `L` from smooth representations of `G` to a category with zero morphisms is left
adjoint to `R`, for instance a Jacquet functor and parabolic induction, then a nonzero morphism
`L V ⟶ W` gives an embedding of an irreducible `V` into `R W`.

## Main results

* `Representation.IsIrreducible.apply_eq_zero_of_forall_mem_invariants`: a map from `τ` to an
  irreducible representation with nonzero `C`-invariants kills the kernel of every map from `τ` that
  is injective on `τ^C`.
* `Representation.IsIrreducible.nonempty_equiv_of_forall_mem_invariants`: two irreducible
  representations receiving maps from `τ` that are injective on `τ^C ≠ 0` are equivalent.
* `CategoryTheory.Adjunction.injective_homEquiv_of_isIrreducible_of_ne_zero`: for an adjunction,
  the morphism out of an irreducible representation which corresponds to a nonzero morphism is
  injective.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §4.2, Lemma 7, p. 19.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §4.3, Proposition and Corollary, pp. 38–39.
-/

public section

namespace Representation

variable {A G V W : Type*} [Field A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
  {ρ : Representation A G V} {σ : Representation A G W}

variable {C : Subgroup G} [CompactSpace C]

/-- An intertwining map `f` from a smooth to an irreducible representation with nonzero
`C`-invariants kills the kernel of every intertwining map `h` that is injective on
`C`-invariants. -/
theorem IsIrreducible.apply_eq_zero_of_forall_mem_invariants [ρ.IsIrreducible]
    (hC : TauCeti.HasUnitProOrder A C) (hρ : invariants (ρ.comp C.subtype) ≠ ⊥)
    {X : Type*} [AddCommGroup X] [Module A X] {τ : Representation A G X} [IsSmooth τ]
    (f : τ.IntertwiningMap ρ) (h : τ.IntertwiningMap σ)
    (hh : ∀ x ∈ invariants (τ.comp C.subtype), h x = 0 → x = 0) {x : X} (hx : h x = 0) :
    f x = 0 := by
  rcases IsIrreducible.surjective_or_eq_zero f with hf | hf
  swap
  · simp [hf]
  have := IsSmooth.of_surjective f hf
  -- The image under `f` of the kernel of `h` has no nonzero `C`-invariants, so it is not `⊤`.
  let S : Subrepresentation ρ := (f.comp h.ker.subtype).range
  have hS : S ≠ ⊤ := fun hS ↦ by
    obtain ⟨w, hwC, hw⟩ := (Submodule.ne_bot_iff _).1 hρ
    have hwS : w ∈ S := hS ▸ Subrepresentation.mem_top
    obtain ⟨⟨z, hz⟩, hzw⟩ := (IntertwiningMap.mem_range _ _ _ _).1 hwS
    rw [IntertwiningMap.comp_apply, Subrepresentation.coe_subtype] at hzw
    refine hw ?_
    have hez : smoothAverage (τ.comp C.subtype) hC z = 0 :=
      hh _ (smoothAverage_apply_mem_invariants _ hC z)
        (smoothAverage_apply_mem (τ.comp C.subtype) hC (h.ker.res C.subtype) hz)
    have := (f.res C.subtype).map_smoothAverage _ hC z
    simp only [IntertwiningMap.coe_res, hez, map_zero] at this
    rw [← smoothAverage_apply_of_mem_invariants _ hC hwC, ← hzw]
    exact this.symm
  have hx' : f x ∈ S := (IntertwiningMap.mem_range _ _ _ _).2
    ⟨⟨x, (IntertwiningMap.mem_ker _ _ _ _).2 hx⟩, by simp⟩
  rwa [(IsSimpleOrder.eq_bot_or_eq_top S).resolve_right hS, Subrepresentation.mem_bot] at hx'

/-- **Two irreducible quotients seen by the same `C`-invariants are equivalent.** If a smooth
representation `τ` with nonzero `C`-invariants has intertwining maps to two irreducible
representations, both injective on `τ^C`, then these two representations are equivalent. -/
theorem IsIrreducible.nonempty_equiv_of_forall_mem_invariants [ρ.IsIrreducible] [σ.IsIrreducible]
    (hC : TauCeti.HasUnitProOrder A C) {X : Type*} [AddCommGroup X] [Module A X]
    {τ : Representation A G X} [IsSmooth τ]
    (f : τ.IntertwiningMap ρ) (h : τ.IntertwiningMap σ)
    (hf : ∀ x ∈ invariants (τ.comp C.subtype), f x = 0 → x = 0)
    (hh : ∀ x ∈ invariants (τ.comp C.subtype), h x = 0 → x = 0)
    (hτ : invariants (τ.comp C.subtype) ≠ ⊥) : Nonempty (ρ.Equiv σ) := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hτ
  have hρ : invariants (ρ.comp C.subtype) ≠ ⊥ := (Submodule.ne_bot_iff _).2
    ⟨f x, by simpa only [IntertwiningMap.toLinearMap_apply, IntertwiningMap.coe_res] using
      (f.res C.subtype).map_invariants_le (Submodule.mem_map_of_mem hx), (hx0 <| hf x hx ·)⟩
  have hσ : invariants (σ.comp C.subtype) ≠ ⊥ := (Submodule.ne_bot_iff _).2
    ⟨h x, by simpa only [IntertwiningMap.toLinearMap_apply, IntertwiningMap.coe_res] using
      (h.res C.subtype).map_invariants_le (Submodule.mem_map_of_mem hx), (hx0 <| hh x hx ·)⟩
  refine ⟨IntertwiningMap.equivOfSurjectiveOfKerEq f h
    ((IsIrreducible.surjective_or_eq_zero f).resolve_right fun h0 ↦ hx0 (hf x hx (by simp [h0])))
    ((IsIrreducible.surjective_or_eq_zero h).resolve_right fun h0 ↦ hx0 (hh x hx (by simp [h0])))
    (SetLike.ext fun x ↦ ?_)⟩
  rw [IntertwiningMap.mem_ker, IntertwiningMap.mem_ker]
  exact ⟨IsIrreducible.apply_eq_zero_of_forall_mem_invariants hC hσ h f hf,
    IsIrreducible.apply_eq_zero_of_forall_mem_invariants hC hρ f h hh⟩

end Representation

namespace CategoryTheory.Adjunction

open Representation TauCeti

/-- **Embedding an irreducible representation by adjunction**: let `L` be a functor from smooth
representations of `G` over a field to a category with zero morphisms, with right adjoint `R`. If
`V` is irreducible, the morphism `V ⟶ R W` which corresponds to a nonzero morphism `L V ⟶ W` is
injective. -/
theorem injective_homEquiv_of_isIrreducible_of_ne_zero {k G D : Type*} [Field k] [Group G]
    [TopologicalSpace G] [Category* D] [Limits.HasZeroMorphisms D] {L : SmoothRep k G ⥤ D}
    {R : D ⥤ SmoothRep k G} (adj : L ⊣ R) {V : SmoothRep k G} [V.obj.ρ.IsIrreducible] {W : D}
    {f : L.obj V ⟶ W} (hf : f ≠ 0) : Function.Injective (adj.homEquiv V W f).hom.hom := by
  refine (IsIrreducible.injective_or_eq_zero _).resolve_right fun h ↦ hf ?_
  have h0 : adj.homEquiv V W f = 0 := SmoothRep.hom_ext_apply fun v ↦ by
    rw [h, IntertwiningMap.coe_zero, Pi.zero_apply, SmoothRep.zero_hom_hom_apply]
  have := adj.isLeftAdjoint
  rw [← (adj.homEquiv V W).symm_apply_apply f, h0, adj.homEquiv_counit, L.map_zero,
    Limits.zero_comp]

end CategoryTheory.Adjunction
