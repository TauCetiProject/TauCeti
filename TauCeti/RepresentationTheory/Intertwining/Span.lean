/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining

/-!
# Intertwining on a spanning family of vectors or of operators

A linear map between two representations intertwines them as soon as it is equivariant on a
family of vectors spanning the source (`TauCeti.isIntertwiningMap_of_span_eq_top`): both
`φ ∘ r g` and `σ g ∘ φ` are linear and agree on the family (`LinearMap.ext_on_range`).

It also intertwines them as soon as it commutes with enough elements of the monoid: those `t` for
which the pairs `(r t, σ t)` span all the pairs `(r g, σ g)`, since the pairs `(a, b)` of
endomorphisms with `φ ∘ a = b ∘ φ` form a submodule.

## Main results

* `TauCeti.isIntertwiningMap_of_span_eq_top`: a linear map equivariant on a spanning family
  intertwines.
* `Representation.isIntertwiningMap_of_forall_mem_span`: a linear map is an intertwining map if it
  commutes with a set of elements `t` for which the pairs `(ρ t, σ t)` span all pairs `(ρ g, σ g)`.
-/

public section

namespace TauCeti

/-- **Intertwining on a spanning family.** An `L`-linear map `φ` between representations `r` and
`σ` intertwines them if `φ (r g (v j)) = σ g (φ (v j))` on a family `v` spanning the source. -/
theorem isIntertwiningMap_of_span_eq_top {L Γ Q W J : Type*} [Semiring L] [Monoid Γ]
    [AddCommMonoid Q] [Module L Q] [AddCommMonoid W] [Module L W] {r : Representation L Γ Q}
    {σ : Representation L Γ W} {v : J → Q} (hv : Submodule.span L (Set.range v) = ⊤)
    {φ : Q →ₗ[L] W} (hφ : ∀ j g, φ (r g (v j)) = σ g (φ (v j))) : r.IsIntertwiningMap σ φ where
  isIntertwining g := LinearMap.congr_fun <|
    LinearMap.ext_on_range (f := φ ∘ₗ r g) (g := σ g ∘ₗ φ) hv fun j => hφ j g

end TauCeti

/-- **Intertwining on a spanning set of operators.** If the pairs `(ρ t, σ t)` for `t ∈ T` span all
pairs `(ρ g, σ g)`, a map is an intertwining map as soon as it commutes with the elements of `T`. -/
theorem Representation.isIntertwiningMap_of_forall_mem_span {K G V W : Type*} [CommSemiring K]
    [Monoid G] [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
    {ρ : Representation K G V} {σ : Representation K G W} {T : Set G}
    (hT : ∀ g, (ρ g, σ g) ∈ Submodule.span K ((fun t ↦ (ρ t, σ t)) '' T)) (f : V →ₗ[K] W)
    (hf : ∀ t ∈ T, f ∘ₗ ρ t = σ t ∘ₗ f) : ρ.IsIntertwiningMap σ f := by
  let N := LinearMap.eqLocus (LinearMap.llcomp K V V W f ∘ₗ .fst K _ _)
    (LinearMap.lcomp K W f ∘ₗ .snd K (Module.End K V) _)
  have hN (a : Module.End K V) (b : Module.End K W) : (a, b) ∈ N ↔ f ∘ₗ a = b ∘ₗ f := by
    rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, LinearMap.llcomp_apply', LinearMap.lcomp_apply']
  have h : Submodule.span K ((fun t ↦ (ρ t, σ t)) '' T) ≤ N := by
    rw [Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    exact (hN _ _).2 (hf t ht)
  exact ⟨fun g ↦ LinearMap.congr_fun ((hN _ _).1 (h (hT g)))⟩
