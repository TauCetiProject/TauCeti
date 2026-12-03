/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FittingIdeal.Content
public import TauCeti.RingTheory.Grassmannian.BaseChange

/-!
# Incidence conditions between Grassmannian points

For two quotient Grassmannian points `N` and `P` of the same module, the containment
`N.toSubmodule ≤ P.toSubmodule` means that the quotient map by `P` factors through the quotient
by `N`. The content of the image of `N` in the quotient by `P` defines its incidence ideal.
This ideal vanishes exactly when the containment holds, and its formation commutes with
arbitrary base change. Thus it defines a closed condition on pairs of Grassmannian points,
including consecutive members of a flag.

More generally, for points `N` of the Grassmannian of `M` and `P` of that of `M'`, and a linear
map `f : M → M'`, the content of the image of `N` under `f` followed by the quotient map by `P`
is the ideal `N.mapIncidenceLocus f P`, which vanishes exactly when `f(N) ⊆ P`. Its formation
commutes with base change of the two points and of `f`. Containment is the case `f = id`
(`Module.Grassmannian.mapIncidenceLocus_id`), and stability of `N` under an endomorphism is the
case `P = N` (`Module.Grassmannian.stableLocus`). For `f` an inclusion between lattices of a
periodic lattice chain, the condition `f(N) ⊆ P` is a transition condition of the lattice-chain
models of Rapoport–Zink.

## References

* M. Rapoport, Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141 (1996), Definition 3.27, for the transition conditions of lattice-chain models.

The construction uses the projective-module content developed in
`TauCeti.RingTheory.FittingIdeal.Content`.
-/

public section

universe u v v' w

open TensorProduct

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {M' : Type v'} [AddCommGroup M'] [Module R M'] {k l : ℕ}

/-- The ideal imposing containment of the submodule of `N` in that of `P`: the content of the
image of `N` in the finite projective quotient by `P`. -/
noncomputable def incidenceLocus (N : G(k, M; R)) (P : G(l, M; R)) : Ideal R :=
  (N.toSubmodule.map P.toSubmodule.mkQ).minorsIdeal 1

/-- The incidence ideal is the ideal of `1 × 1` minors of the image in the second quotient. -/
theorem incidenceLocus_def (N : G(k, M; R)) (P : G(l, M; R)) :
    N.incidenceLocus P = (N.toSubmodule.map P.toSubmodule.mkQ).minorsIdeal 1 :=
  (rfl)

/-- An ideal contains the incidence ideal exactly when it contains every functional evaluated
on the image of a vector of `N` in the quotient by `P`. -/
theorem incidenceLocus_le_iff (N : G(k, M; R)) (P : G(l, M; R)) (J : Ideal R) :
    N.incidenceLocus P ≤ J ↔
      ∀ (φ : Module.Dual R (M ⧸ P.toSubmodule)) (x : M),
        x ∈ N.toSubmodule → φ (P.toSubmodule.mkQ x) ∈ J := by
  rw [incidenceLocus_def, Submodule.minorsIdeal_one_le_iff]
  refine ⟨fun h φ x hx ↦ h φ _ ⟨x, hx, rfl⟩, ?_⟩
  rintro h φ _ ⟨x, hx, rfl⟩
  exact h φ x hx

/-- The incidence ideal vanishes precisely when the submodule of `N` is contained in that of
`P`. This holds over an arbitrary commutative ring. -/
@[simp]
theorem incidenceLocus_eq_bot_iff (N : G(k, M; R)) (P : G(l, M; R)) :
    N.incidenceLocus P = ⊥ ↔ N.toSubmodule ≤ P.toSubmodule := by
  rw [incidenceLocus_def, eq_bot_iff, Submodule.minorsIdeal_one_le_iff_le_smul_top]
  rw [Submodule.bot_smul, Submodule.map_le_iff_le_comap, Submodule.comap_bot,
    Submodule.ker_mkQ]

/-- The ideal imposing that a linear map `f` sends the submodule of `N` into that of `P`: the
content of the image of `N` under `f` followed by the projection to the finite projective
quotient by `P`. -/
noncomputable def mapIncidenceLocus (N : G(k, M; R)) (f : M →ₗ[R] M') (P : G(l, M'; R)) :
    Ideal R :=
  (N.toSubmodule.map (P.toSubmodule.mkQ ∘ₗ f)).minorsIdeal 1

/-- `N.mapIncidenceLocus f P` is the content of the image of `N` in the quotient by `P`
under `f`. -/
theorem mapIncidenceLocus_def (N : G(k, M; R)) (f : M →ₗ[R] M') (P : G(l, M'; R)) :
    N.mapIncidenceLocus f P = (N.toSubmodule.map (P.toSubmodule.mkQ ∘ₗ f)).minorsIdeal 1 :=
  (rfl)

/-- An ideal contains `N.mapIncidenceLocus f P` exactly when it contains every functional on the
quotient by `P` evaluated at the class of `f x`, for every vector `x` of `N`. -/
theorem mapIncidenceLocus_le_iff (N : G(k, M; R)) (f : M →ₗ[R] M') (P : G(l, M'; R))
    (J : Ideal R) :
    N.mapIncidenceLocus f P ≤ J ↔
      ∀ (φ : Module.Dual R (M' ⧸ P.toSubmodule)) (x : M),
        x ∈ N.toSubmodule → φ (P.toSubmodule.mkQ (f x)) ∈ J := by
  rw [mapIncidenceLocus_def, Submodule.minorsIdeal_one_le_iff]
  refine ⟨fun h φ x hx ↦ h φ _ ⟨x, hx, rfl⟩, ?_⟩
  rintro h φ _ ⟨x, hx, rfl⟩
  exact h φ x hx

/-- `N.mapIncidenceLocus f P` vanishes precisely when `f` sends the submodule of `N` into that of
`P`. This holds over an arbitrary commutative ring. -/
@[simp]
theorem mapIncidenceLocus_eq_bot_iff (N : G(k, M; R)) (f : M →ₗ[R] M') (P : G(l, M'; R)) :
    N.mapIncidenceLocus f P = ⊥ ↔ N.toSubmodule.map f ≤ P.toSubmodule := by
  rw [mapIncidenceLocus_def, eq_bot_iff, Submodule.minorsIdeal_one_le_iff_le_smul_top,
    Submodule.bot_smul, Submodule.map_le_iff_le_comap, Submodule.comap_bot, LinearMap.ker_comp,
    Submodule.ker_mkQ, ← Submodule.map_le_iff_le_comap]

/-- The containment ideal is the incidence ideal along the identity. -/
@[simp]
theorem mapIncidenceLocus_id (N : G(k, M; R)) (P : G(l, M; R)) :
    N.mapIncidenceLocus LinearMap.id P = N.incidenceLocus P := by
  rw [mapIncidenceLocus_def, LinearMap.comp_id, incidenceLocus_def]

variable {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- **The incidence ideal along a linear map commutes with base change.** For
`g : A →ₐ[R] B`, the incidence ideal of the base changes of `N` and `P` along the base change of
`f` to `B` is generated by the image under `g` of that of `N` and `P` along the base change of
`f` to `A`. -/
@[simp]
theorem mapIncidenceLocus_map (g : A →ₐ[R] B) (N : G(k, A ⊗[R] M; A)) (f : M →ₗ[R] M')
    (P : G(l, A ⊗[R] M'; A)) :
    (map g N).mapIncidenceLocus (f.baseChange B) (map g P) =
      Ideal.map g (N.mapIncidenceLocus (f.baseChange A) P) := by
  algebraize [g.toRingHom]
  -- `algebraize` makes `g` the structure map of `B` as an `A`-algebra
  have hg : IsScalarTower.toAlgHom R A B = g := AlgHom.ext fun _ ↦ rfl
  have hP := map_toAlgHom_toSubmodule (B := B) P
  rw [hg] at hP
  -- the quotient by the base change of `P` is the base change of the quotient by `P`
  let e : ((B ⊗[R] M') ⧸ (map g P).toSubmodule) ≃ₗ[B]
      B ⊗[A] ((A ⊗[R] M') ⧸ P.toSubmodule) :=
    (Submodule.quotEquivOfEq _ _ hP).trans
      ((baseChangeMkQ B P.toSubmodule).quotKerEquivOfSurjective
        (baseChangeMkQ_surjective P.toSubmodule))
  -- under `e`, the image of the base change of `N` is spanned by the image of that of `N`
  have himage : ((map g N).toSubmodule.map ((map g P).toSubmodule.mkQ ∘ₗ f.baseChange B)).map
      (e : _ →ₗ[B] _) = Submodule.span B (TensorProduct.mk A B _ 1 ''
        (N.toSubmodule.map (P.toSubmodule.mkQ ∘ₗ f.baseChange A) :
          Set ((A ⊗[R] M') ⧸ P.toSubmodule))) := by
    rw [map_toSubmodule_eq_span g N, Submodule.map_span, Submodule.map_span]
    simp only [Submodule.map_coe, Set.image_image]
    refine congrArg _ (Set.image_congr fun x _ ↦ ?_)
    simp [e, ← hg, ← LinearMap.rTensor_baseChange]
  rw [mapIncidenceLocus_def, ← Submodule.minorsIdeal_map_equiv e, himage,
    (TensorProduct.isBaseChange A _ B).minorsIdeal_one_span_image, mapIncidenceLocus_def]
  rfl

/-- The incidence ideal commutes with simultaneous base change of both Grassmannian points
along an arbitrary algebra map. -/
@[simp]
theorem incidenceLocus_map (f : A →ₐ[R] B) (N : G(k, A ⊗[R] M; A))
    (P : G(l, A ⊗[R] M; A)) :
    (map f N).incidenceLocus (map f P) = Ideal.map f (N.incidenceLocus P) := by
  simpa using mapIncidenceLocus_map f N LinearMap.id P

/-- The incidence ideal against a fixed quotient commutes with coefficient maps. -/
@[simp]
theorem incidenceLocus_baseChange_map (f : A →ₐ[R] B) (T : G(k, A ⊗[R] M; A))
    (P : G(l, M; R)) :
    (map f T).incidenceLocus (P.baseChange B) =
      Ideal.map f (T.incidenceLocus (P.baseChange A)) := by
  rw [← map_baseChange f P, incidenceLocus_map]

end Module.Grassmannian
