/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Coinduced
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Linear
public import TauCeti.RepresentationTheory.Rep.MonomialBasis
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.LinearAlgebra.End.DiagonalAction

/-!
# Tate cohomology of monomial representations: free orbits do not contribute

Let `C` be a representation of a finite group `G` with a *monomial* basis: the basis is indexed by
a `G`-set `X`, and `g` sends the basis vector at `x` to a scalar multiple of the basis vector at
`g • x`. Permutation representations are the case in which all scalars are `1`; the signs of a
tensor power of a graded module are another source of examples.

The basis vectors whose index has trivial stabilizer span a representation induced from the trivial
subgroup, so they do not contribute to Tate cohomology. We state this for a morphism `f : A ⟶ C`
which identifies a basis of `A` with a part of the basis of `C`. If the remaining indices have
trivial stabilizer, then `f` induces an isomorphism on Tate cohomology in every integer degree
(`TauCeti.TateCohomology.isIso_map_of_monomialBasis`).

The proof exhibits `A` as a direct summand. The linear map `C → A` that kills the remaining basis
vectors is a morphism of representations `r` (`Rep.monomialRetraction`) with `f ≫ r = 𝟙 A`. The
complementary idempotent `𝟙 C - r ≫ f` vanishes on the lines spanned by the basis vectors with a
nontrivial stabilizer, and `G` permutes the other lines freely.

More generally, let `C` be the internal direct sum of submodules permuted by `G`, not necessarily
free of rank one. A morphism `φ` from `C` which vanishes on the summands with a nontrivial
stabilizer is the norm `x ↦ ∑ g, g φ(π(g⁻¹ x))`, where `π` is the projection onto the summands at
chosen representatives of the orbits, and a norm induces zero on Tate cohomology
(`TauCeti.TateCohomology.map_eq_zero_of_isInternal`). No finiteness of `X` is needed.

## Main results

* `TauCeti.TateCohomology.map_eq_zero_of_isInternal`: a morphism which vanishes on the summands
  with a nontrivial stabilizer induces zero on Tate cohomology.
* `TauCeti.TateCohomology.isZero_of_isInternal`: a representation which is the direct sum of
  submodules permuted freely by `G` has no Tate cohomology.
* `TauCeti.TateCohomology.isIso_map_of_isInternal`: the inclusion of a direct summand which contains
  the summands with a nontrivial stabilizer induces isomorphisms on Tate cohomology.
* `TauCeti.TateCohomology.isIso_map_of_monomialBasis`: `f` induces isomorphisms on Tate cohomology.
* `TauCeti.TateCohomology.map_monomialRetraction_comp_map`: the inverse is induced by the
  retraction.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter VI, §§5 and 8.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MulAction Module

namespace TauCeti.TateCohomology

variable {k G : Type u} [CommRing k] [Group G] {A C : Rep.{u} k G} {X Y : Type*}
  (f : A ⟶ C) (a : Basis Y k A.V) (b : Basis X k C.V) {e : Y → X}
  (he : Function.Injective e) (hf : ∀ y, f.hom (a y) = b (e y))
  [MulAction G X] (hb : ∀ g x, ∃ u : k, C.ρ g (b x) = u • b (g • x))

section Fintype

variable [Fintype G]

/-- **Freely permuted summands do not contribute to Tate cohomology.** Let the module of `C` be the
internal direct sum of submodules `ℳ x` indexed by a `G`-set `X`, such that `g` maps `ℳ x` into
`ℳ (g • x)`. A morphism from `C` which vanishes on the summands whose index has a nontrivial
stabilizer induces zero on Tate cohomology in every degree. -/
theorem map_eq_zero_of_isInternal [DecidableEq X] {D : Rep.{u} k G} (φ : C ⟶ D)
    (ℳ : X → Submodule k C.V) (hℳ : DirectSum.IsInternal ℳ)
    (hρ : ∀ g x, ∀ v ∈ ℳ x, C.ρ g v ∈ ℳ (g • x))
    (hφ : ∀ x, stabilizer G x ≠ ⊥ → ∀ v ∈ ℳ x, φ.hom v = 0) (n : ℤ) :
    (tateCohomologyFunctor n).map φ = 0 := by
  classical
  -- `φ` is the norm of `φ ∘ π`, for the projection `π` onto the summands at the representatives.
  let π : C.V →ₗ[k] C.V :=
    hℳ.diagonalAlgHom fun x ↦ if (⟦x⟧ : orbitRel.Quotient G X).out = x then 1 else 0
  have hπ {x : X} {v : C.V} (hv : v ∈ ℳ x) :
      π v = if (⟦x⟧ : orbitRel.Quotient G X).out = x then v else 0 := by
    rw [hℳ.diagonalAlgHom_apply_of_mem _ hv, ite_smul, one_smul, zero_smul]
  refine map_eq_zero_of_hom_apply_eq_sum φ (φ.hom.toLinearMap ∘ₗ π) (fun v ↦ ?_) n
  induction v using hℳ.induction with
  | mem x v hv =>
    have hterm (g : G) : D.ρ g ((φ.hom.toLinearMap ∘ₗ π) (C.ρ g⁻¹ v)) =
        if (⟦g⁻¹ • x⟧ : orbitRel.Quotient G X).out = g⁻¹ • x then φ.hom v else 0 := by
      rw [LinearMap.comp_apply, hπ (hρ g⁻¹ x v hv), Representation.IntertwiningMap.coe_toLinearMap,
        apply_ite φ.hom, apply_ite (D.ρ g), ← Rep.hom_comm_apply, C.ρ.self_inv_apply, map_zero,
        map_zero]
    simp only [hterm]
    by_cases hx : stabilizer G x = ⊥
    · exact (sum_ite_out_mk_inv_smul_eq hx _).symm
    · simp [hφ x hx v hv]
  | zero => simp
  | add v w hv hw =>
    simp only [map_add, Finset.sum_add_distrib]
    rw [← hv, ← hw]

/-- **Freely permuted summands have no Tate cohomology.** If the module of `C` is the internal
direct sum of submodules `ℳ x` indexed by a `G`-set `X` with trivial stabilizers, and `g` maps
`ℳ x` into `ℳ (g • x)`, then the Tate cohomology of `C` vanishes in every degree. -/
theorem isZero_of_isInternal [DecidableEq X] (ℳ : X → Submodule k C.V)
    (hℳ : DirectSum.IsInternal ℳ) (hρ : ∀ g x, ∀ v ∈ ℳ x, C.ρ g v ∈ ℳ (g • x))
    (hfree : ∀ x : X, stabilizer G x = ⊥) (n : ℤ) : IsZero (tateCohomology C n) := by
  rw [IsZero.iff_id_eq_zero, ← (tateCohomologyFunctor n).map_id]
  exact map_eq_zero_of_isInternal (𝟙 C) ℳ hℳ hρ (fun x hx ↦ absurd (hfree x) hx) n

/-- Let the module of `C` be the internal direct sum of submodules `ℳ x` indexed by a `G`-set `X`,
such that `g` maps `ℳ x` into `ℳ (g • x)`. If `f : A ⟶ C` and `r : C ⟶ A` are such that `r ≫ f` is
the identity on the summands whose index has a nontrivial stabilizer, then `r` induces a right
inverse of the map induced by `f` on Tate cohomology. If moreover `f ≫ r = 𝟙 A`, both maps are
isomorphisms (`isIso_map_of_isInternal`). -/
theorem map_comp_map_eq_id_of_isInternal [DecidableEq X] (r : C ⟶ A) (ℳ : X → Submodule k C.V)
    (hℳ : DirectSum.IsInternal ℳ) (hρ : ∀ g x, ∀ v ∈ ℳ x, C.ρ g v ∈ ℳ (g • x))
    (hr : ∀ x, stabilizer G x ≠ ⊥ → ∀ v ∈ ℳ x, f.hom (r.hom v) = v) (n : ℤ) :
    (tateCohomologyFunctor n).map r ≫ (tateCohomologyFunctor n).map f =
      𝟙 (tateCohomology C n) := by
  have h := map_eq_zero_of_isInternal (𝟙 C - r ≫ f) ℳ hℳ hρ (fun x hx v hv ↦ by
    rw [Rep.sub_hom, Representation.IntertwiningMap.coe_sub, Pi.sub_apply, Rep.id_apply,
      Rep.comp_apply, hr x hx v hv, sub_self]) n
  rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, CategoryTheory.Functor.map_id] at h
  exact h.symm

/-- **Freely permuted complements do not contribute to Tate cohomology.** Let the module of `C` be
the internal direct sum of submodules `ℳ x` indexed by a `G`-set `X`, such that `g` maps `ℳ x` into
`ℳ (g • x)`. If `f : A ⟶ C` has a retraction `r` such that `r ≫ f` is the identity on the summands
whose index has a nontrivial stabilizer, then `f` induces an isomorphism on Tate cohomology in every
degree. -/
theorem isIso_map_of_isInternal [DecidableEq X] (r : C ⟶ A) (hfr : f ≫ r = 𝟙 A)
    (ℳ : X → Submodule k C.V) (hℳ : DirectSum.IsInternal ℳ)
    (hρ : ∀ g x, ∀ v ∈ ℳ x, C.ρ g v ∈ ℳ (g • x))
    (hr : ∀ x, stabilizer G x ≠ ⊥ → ∀ v ∈ ℳ x, f.hom (r.hom v) = v) (n : ℤ) :
    IsIso ((tateCohomologyFunctor n).map f) :=
  ⟨(tateCohomologyFunctor n).map r, by
    rw [← Functor.map_comp, hfr, CategoryTheory.Functor.map_id],
    map_comp_map_eq_id_of_isInternal f r ℳ hℳ hρ hr n⟩

variable (hfree : ∀ x ∉ Set.range e, stabilizer G x = ⊥)

include hfree in
/-- If the basis vectors of `C` outside the image of `f` have indices with trivial stabilizer, then
the retraction of `f` induces a right inverse, hence the inverse, of the map induced by `f` on Tate
cohomology. -/
@[reassoc]
theorem map_monomialRetraction_comp_map (n : ℤ) :
    (tateCohomologyFunctor n).map (Rep.monomialRetraction f a b he hf hb) ≫
      (tateCohomologyFunctor n).map f = 𝟙 (tateCohomology C n) := by
  classical
  -- `C` is the direct sum of the lines spanned by the basis vectors.
  refine map_comp_map_eq_id_of_isInternal f _ _ (b.isInternal_span_image_fiber id)
    (fun g x v hv ↦ ?_) (fun x hx v hv ↦ ?_) n
  · obtain ⟨u, hu⟩ := hb g x
    simp only [id_eq, Set.ofPred_eq_eq_singleton, Set.image_singleton,
      Submodule.mem_span_singleton] at hv ⊢
    obtain ⟨c, rfl⟩ := hv
    exact ⟨c * u, by rw [(C.ρ g).map_smul, hu, smul_smul]⟩
  · obtain ⟨y, rfl⟩ := not_imp_comm.1 (hfree x) hx
    simp only [id_eq, Set.ofPred_eq_eq_singleton, Set.image_singleton,
      Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    rw [map_smul (Rep.monomialRetraction ..).hom, map_smul f.hom,
      Rep.monomialRetraction_hom_basis, hf]

include a b he hf hb hfree in
/-- **Free orbits of a monomial basis do not contribute to Tate cohomology.** Let `C` be a
representation of a finite group `G` with a basis `b` indexed by a `G`-set `X` such that `g` sends
`b x` to a multiple of `b (g • x)`. Let `f : A ⟶ C` send a basis of `A` injectively to basis vectors
of `C`. If the indices of the other basis vectors have trivial stabilizer, then `f` induces an
isomorphism on Tate cohomology in every degree. -/
theorem isIso_map_of_monomialBasis (n : ℤ) : IsIso ((tateCohomologyFunctor n).map f) :=
  ⟨(tateCohomologyFunctor n).map (Rep.monomialRetraction f a b he hf hb), by
    rw [← Functor.map_comp, Rep.comp_monomialRetraction, CategoryTheory.Functor.map_id],
    map_monomialRetraction_comp_map f a b he hf hb hfree n⟩

end Fintype

end TauCeti.TateCohomology
