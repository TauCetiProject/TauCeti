/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LHom.Basic

/-!
# L-homomorphisms into a closed subgroup

Let `W` act on affine groups `G₁`, `G₂` and `N` over a topological ring `E`, and let `ι : N → G₂` be
an equivariant closed immersion. This file characterizes the L-homomorphisms from `G₁(E) ⋊ W` to
`G₂(E) ⋊ W` that factor through `N(E) ⋊ W`. These are the pairs `(f, a)` for which `f` factors
through `N` and `a` has values in `N(E)`, and the factorization is unique. For example, `N` can be a
classical group in its standard representation.

In coordinates `ι` is a surjective homomorphism of Hopf algebras.

## Main results

* `TauCeti.Langlands.LHom.ofEquivariant_comp_injective`: an L-homomorphism to `N(E) ⋊ W` is
  determined by its composite with `ι`.
* `TauCeti.Langlands.LHom.exists_ofEquivariant_comp_eq_iff`: the L-homomorphisms that factor through
  `N(E) ⋊ W`.

## References

* A. Borel, *Automorphic L-functions*, §15.1.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LHom

universe u

variable {E : Type u} [CommRing E] [TopologicalSpace E] [IsTopologicalSemiring E]
  {A B C : _root_.CommHopfAlgCat.{u} E} {W : Type*} [Group W] [TopologicalSpace W]
  {σ : W →* Aut A} {τ : W →* Aut B} {υ : W →* Aut C} {ι : B ⟶ C}

/-- **An L-homomorphism to a closed subgroup is determined by its composite with the inclusion.** -/
theorem ofEquivariant_comp_injective (hι : Function.Surjective ι.hom)
    (h : ∀ w, (τ w).asIso.hom ≫ ι = ι ≫ (υ w).asIso.hom) :
    Function.Injective fun φ : LHom σ υ ↦ (ofEquivariant ι h).comp φ := fun φ ψ hφ ↦ by
  have : Epi ι := ConcreteCategory.epi_of_surjective ι hι
  refine LHom.ext ((cancel_epi ι).1 (by simpa using congrArg hom hφ)) <|
    CrossedCocycle.ext fun w ↦ (ι.hom.isEmbedding_mapDomain_of_surjective hι).injective ?_
  simpa [-BialgHom.mapDomain_apply] using congrArg (fun χ ↦ χ.cocycle w) hφ

/-- **L-homomorphisms into a closed subgroup.** An L-homomorphism `(f, a)` factors through the
closed subgroup given by `ι` exactly when `f` factors through it and the values of `a` are points of
it. -/
theorem exists_ofEquivariant_comp_eq_iff (hι : Function.Surjective ι.hom)
    (h : ∀ w, (τ w).asIso.hom ≫ ι = ι ≫ (υ w).asIso.hom) {φ : LHom σ τ} :
    (∃ ψ : LHom σ υ, (ofEquivariant ι h).comp ψ = φ) ↔
      (∃ f : C ⟶ A, ι ≫ f = φ.hom) ∧
        ∀ w, φ.cocycle w ∈ (BialgHom.mapDomain (A := E) ι.hom).range := by
  refine ⟨?_, fun ⟨⟨f, hf⟩, ha⟩ ↦ ?_⟩
  · rintro ⟨ψ, rfl⟩
    exact ⟨⟨ψ.hom, by simp⟩, fun w ↦ ⟨ψ.cocycle w, by simp [-BialgHom.mapDomain_apply]⟩⟩
  have : Epi ι := ConcreteCategory.epi_of_surjective ι hι
  have hemb := ι.hom.isEmbedding_mapDomain_of_surjective (R := E) hι
  choose a ha using ha
  have hact (w : W) (x : WithConv (C →ₐ[E] E)) : BialgHom.mapDomain ι.hom (pointsAction υ E w x) =
      pointsAction τ E w (BialgHom.mapDomain ι.hom x) := by
    simpa using (ofEquivariant ι h).mapDomain_pointsAction w x
  refine ⟨⟨f, ⟨a, fun w w' ↦ hemb.injective ?_⟩, ?_, fun w ↦ (cancel_epi ι).1 ?_⟩,
    LHom.ext (by simpa using hf) (CrossedCocycle.ext fun w ↦ ?_)⟩
  · rw [map_mul, hact, ha, ha, ha, φ.cocycle.apply_mul]
  · exact hemb.continuous_iff.2 (φ.continuous_cocycle.congr fun w ↦ (ha w).symm)
  · rw [CommHopfAlgCat.Hom.comp_smul, CrossedCocycle.coe_mk, ha, ← Category.assoc, ← map_inv,
      ← h, map_inv, Category.assoc, hf, φ.cocycle_smul, ← hf, Category.assoc]
  · simpa [-BialgHom.mapDomain_apply] using ha w

end TauCeti.Langlands.LHom
