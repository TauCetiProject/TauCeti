/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Ring.Action.Field
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Tactic.LinearCombination

/-!
# Twisting graded semilinear objects by a cochain

Let a group `Γ` act on a field `L` by ring automorphisms and on an additive group `Λ` by
additive automorphisms. A graded semilinear object is a graded `L`-vector space with maps `φ g`.
Each `φ g` is semilinear for the action of `g` and maps the degree `ξ` part into the degree
`g • ξ` part. A class `α : Γ → Γ → Λ → Lˣ` fixes the law of these maps.

Let `b : Γ → Λ → Lˣ` be a normalized cochain. Scaling the degree `η` part by `b g η` turns
`φ g` into a new map `φ' g`. If a class `α'` satisfies the cochain identity with `α` and `b`,
the twisted objects form a category equivalent to the category for `α'`. The equivalence uses
the same graded linear maps on morphisms. Its inverse uses the cochain `b⁻¹`.

## Main definitions

* `TauCeti.GradedSemilinear.Obj`: a graded semilinear object with class `α`.
* `TauCeti.GradedSemilinear.Morph`: a graded linear map that commutes with all `φ g`.
* `TauCeti.GradedSemilinear.TwistData`: a normalized cochain with the cochain identity.
* `TauCeti.GradedSemilinear.Obj.scale`: multiplication by a scalar that depends on the degree.
* `TauCeti.GradedSemilinear.TwistData.twistObj`: the twisted object.
* `TauCeti.GradedSemilinear.TwistData.twistMorph`: the twisted morphism.
* `TauCeti.GradedSemilinear.TwistData.twistFunctor`: the twist functor.
* `TauCeti.GradedSemilinear.TwistData.symm`: the inverse cochain.
* `TauCeti.GradedSemilinear.TwistData.twistSymmIso`: the isomorphism that undoes the twist.

## Main results

* `TauCeti.GradedSemilinear.Obj.linearMap_ext`: two linear maps agree on each degree part.
* `TauCeti.GradedSemilinear.Obj.scale_of_mem`: the scaling map on a degree part.
* `TauCeti.GradedSemilinear.Obj.scale_inv`: scaling by `c` and then by `c⁻¹` is the identity.
* `TauCeti.GradedSemilinear.Obj.scale_scale_inv`: scaling by `c⁻¹`, then by `c`, is the identity.
* `TauCeti.GradedSemilinear.Obj.scale_comm`: a graded linear map commutes with scaling.
* `TauCeti.GradedSemilinear.Morph.ext'`: two morphisms agree when their linear maps agree.
* `TauCeti.GradedSemilinear.TwistData.twistFunctor_faithful`: the twist functor is faithful.
* `TauCeti.GradedSemilinear.TwistData.twistFunctor_full`: the twist functor is full.
* `TauCeti.GradedSemilinear.TwistData.twistFunctor_isEquivalence`: the twist functor is an
  equivalence.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories* (2015), Remark 4.15.8
  and Proposition 4.15.9.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti.GradedSemilinear

universe u

variable {L : Type u} [Field L] {Γ : Type u} [Group Γ] [MulSemiringAction Γ L]
  {Λ : Type u} [AddCommGroup Λ] [DistribMulAction Γ Λ] [DecidableEq Λ]

/-- A graded semilinear object with class `α`: a graded `L`-vector space with maps `φ g`. -/
structure Obj (α : Γ → Γ → Λ → Lˣ) where
  /-- The underlying space. -/
  V : Type u
  [instAddCommGroup : AddCommGroup V]
  [instModule : Module L V]
  /-- The degree parts. -/
  grading : Λ → Submodule L V
  /-- The degree parts form an internal direct sum. -/
  internal : DirectSum.IsInternal grading
  /-- The additive maps `φ g`. -/
  φ : Γ → V →+ V
  /-- Each `φ g` is semilinear for the action of `g` on `L`. -/
  φ_smul : ∀ (g : Γ) (c : L) (x : V), φ g (c • x) = (g • c) • φ g x
  /-- Each `φ g` maps the degree `ξ` part into the degree `g • ξ` part. -/
  φ_grading : ∀ (g : Γ) (ξ : Λ) (x : V), x ∈ grading ξ → φ g x ∈ grading (g • ξ)
  /-- The map `φ 1` is the identity. -/
  φ_one : ∀ x : V, φ 1 x = x
  /-- The law of the maps `φ g` on the degree `ξ` part. -/
  law : ∀ (g h : Γ) (ξ : Λ) (x : V), x ∈ grading ξ →
    φ g (φ h x) = (α g h ((g * h) • ξ) : L) • φ (g * h) x

attribute [instance] Obj.instAddCommGroup Obj.instModule

variable {α α' : Γ → Γ → Λ → Lˣ}

/-- A morphism of graded semilinear objects: a graded linear map that commutes with each `φ g`. -/
structure Morph (M N : Obj α) where
  /-- The underlying linear map. -/
  f : M.V →ₗ[L] N.V
  /-- The map preserves each degree part. -/
  graded : ∀ (ξ : Λ) (x : M.V), x ∈ M.grading ξ → f x ∈ N.grading ξ
  /-- The map commutes with each `φ g`. -/
  comm : ∀ (g : Γ) (x : M.V), f (M.φ g x) = N.φ g (f x)

/-- Two morphisms are equal when their underlying linear maps are equal. -/
theorem Morph.ext' {M N : Obj α} {f g : Morph M N} (h : f.f = g.f) : f = g := by
  cases f
  cases g
  dsimp only at h
  cases h
  rfl

/-- The category of graded semilinear objects with class `α`. -/
instance : Category.{u} (Obj α) where
  Hom M N := Morph M N
  id M := ⟨LinearMap.id, fun _ _ h => h, fun _ _ => rfl⟩
  comp f g := ⟨g.f ∘ₗ f.f, fun ξ x hx => g.graded ξ _ (f.graded ξ x hx),
    fun h x => by simp only [LinearMap.comp_apply, f.comm, g.comm]⟩
  id_comp _ := Morph.ext' (LinearMap.ext fun _ => rfl)
  comp_id _ := Morph.ext' (LinearMap.ext fun _ => rfl)
  assoc _ _ _ := Morph.ext' (LinearMap.ext fun _ => rfl)

namespace Obj

/-- Two linear maps out of `M.V` agree when they agree on each degree part. -/
theorem linearMap_ext (M : Obj α) {W : Type u} [AddCommGroup W] [Module L W]
    {f g : M.V →ₗ[L] W}
    (h : ∀ (ξ : Λ) (x : M.V), x ∈ M.grading ξ → f x = g x) : f = g := by
  let := M.internal.chooseDecomposition
  exact DirectSum.decompose_lhom_ext M.grading fun ξ => LinearMap.ext fun x =>
    h ξ (x : M.V) x.property

/-- The scaling map: multiplication by `c ξ` on the degree `ξ` part. -/
noncomputable def scale (M : Obj α) (c : Λ → Lˣ) : M.V →ₗ[L] M.V :=
  let := M.internal.chooseDecomposition
  (DirectSum.toModule L Λ M.V fun ξ => (c ξ : L) • (M.grading ξ).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv M.grading).toLinearMap

/-- On the degree `ξ` part the scaling map is multiplication by `c ξ`. -/
theorem scale_of_mem (M : Obj α) (c : Λ → Lˣ) {ξ : Λ} {x : M.V}
    (hx : x ∈ M.grading ξ) : M.scale c x = (c ξ : L) • x := by
  let := M.internal.chooseDecomposition
  simp only [Obj.scale, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply]
  rw [DirectSum.decompose_of_mem _ hx, ← DirectSum.lof_eq_of L, DirectSum.toModule_lof]
  rfl

/-- Scaling by `c` and then by `c⁻¹` is the identity. -/
theorem scale_inv (M : Obj α) (c : Λ → Lˣ) (x : M.V) :
    M.scale (fun ξ => (c ξ)⁻¹) (M.scale c x) = x := by
  have h : M.scale (fun ξ => (c ξ)⁻¹) ∘ₗ M.scale c = LinearMap.id :=
    M.linearMap_ext fun ξ y hy => by
      rw [LinearMap.comp_apply, M.scale_of_mem _ hy,
        M.scale_of_mem _ (Submodule.smul_mem _ _ hy), smul_smul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, one_smul, LinearMap.id_apply]
  exact congrArg (fun f : M.V →ₗ[L] M.V => f x) h

/-- Scaling by `c⁻¹` and then by `c` is the identity. -/
theorem scale_scale_inv (M : Obj α) (c : Λ → Lˣ) (x : M.V) :
    M.scale c (M.scale (fun ξ => (c ξ)⁻¹) x) = x := by
  have h : M.scale (fun ξ => ((c ξ)⁻¹)⁻¹) (M.scale (fun ξ => (c ξ)⁻¹) x) = x :=
    M.scale_inv (fun ξ => (c ξ)⁻¹) x
  have e : (fun ξ => ((c ξ)⁻¹)⁻¹) = c := funext fun ξ => inv_inv (c ξ)
  rw [e] at h
  exact h

/-- A graded linear map commutes with the scaling maps. -/
theorem scale_comm (M : Obj α) {N : Obj α} (f : M.V →ₗ[L] N.V)
    (hf : ∀ (ξ : Λ) (x : M.V), x ∈ M.grading ξ → f x ∈ N.grading ξ)
    (c : Λ → Lˣ) (x : M.V) :
    f (M.scale c x) = N.scale c (f x) := by
  have h : f ∘ₗ M.scale c = N.scale c ∘ₗ f := M.linearMap_ext fun ξ y hy => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, M.scale_of_mem _ hy,
      N.scale_of_mem _ (hf ξ y hy), LinearMap.map_smul]
  exact congrArg (fun g : M.V →ₗ[L] N.V => g x) h

end Obj

/-- A normalized cochain `b` with the cochain identity that links `α` and `α'`. -/
structure TwistData (α α' : Γ → Γ → Λ → Lˣ) where
  /-- The cochain. -/
  b : Γ → Λ → Lˣ
  /-- The cochain is trivial at the identity. -/
  one : ∀ ξ : Λ, b 1 ξ = 1
  /-- The cochain identity on each degree. -/
  law : ∀ (g h : Γ) (ξ : Λ),
    (α' g h ((g * h) • ξ) : L) * (b (g * h) ((g * h) • ξ) : L) =
    (b g (g • h • ξ) : L) * (g • (b h (h • ξ) : L)) * (α g h ((g * h) • ξ) : L)

/-- The inverse cochain `b⁻¹` links `α'` back to `α`. -/
def TwistData.symm (D : TwistData α α') : TwistData α' α where
  b g ξ := (D.b g ξ)⁻¹
  one ξ := by rw [D.one, inv_one]
  law g h ξ := by
    have e := D.law g h ξ
    have hp : (D.b (g * h) ((g * h) • ξ) : L) ≠ 0 := (D.b _ _).ne_zero
    have hq : (D.b g (g • h • ξ) : L) ≠ 0 := (D.b _ _).ne_zero
    have hr : g • (D.b h (h • ξ) : L) ≠ 0 := by
      rw [Ne, smul_eq_zero_iff_eq]
      exact (D.b _ _).ne_zero
    -- Pure field algebra: `a' p = q r a` gives `a p⁻¹ = q⁻¹ r⁻¹ a'`.
    have alg : ∀ a a' p q r : L, p ≠ 0 → q ≠ 0 → r ≠ 0 →
        a' * p = q * r * a → a * p⁻¹ = q⁻¹ * r⁻¹ * a' := by
      intro a a' p q r hp0 hq0 hr0 he
      have ha : a' = q * r * a * p⁻¹ := by
        rw [← he, mul_assoc, mul_inv_cancel₀ hp0, mul_one]
      have hid : q⁻¹ * r⁻¹ * (q * r * a * p⁻¹) =
          (q⁻¹ * q) * (r⁻¹ * r) * a * p⁻¹ := by ring
      rw [ha, hid, inv_mul_cancel₀ hq0, inv_mul_cancel₀ hr0]
      ring
    -- The smul of an inverse: `g • y⁻¹ = (g • y)⁻¹`.
    have hsi : g • (D.b h (h • ξ) : L)⁻¹ = (g • (D.b h (h • ξ) : L))⁻¹ := by
      rw [smul_inv'']
    simp only [Units.val_inv_eq_inv_val]
    rw [hsi]
    exact alg (α g h ((g * h) • ξ) : L) (α' g h ((g * h) • ξ) : L)
      (D.b (g * h) ((g * h) • ξ) : L) (D.b g (g • h • ξ) : L)
      (g • (D.b h (h • ξ) : L)) hp hq hr e

-- The cochain `symm` does not use the decidable equality on `Λ`, so it is omitted here.
omit [DecidableEq Λ] in
/-- The symmetric cochain at `g` and `ξ` is the inverse of `D.b g ξ`. -/
@[simp] theorem TwistData.symm_b (D : TwistData α α') (g : Γ) (ξ : Λ) :
    D.symm.b g ξ = (D.b g ξ)⁻¹ := rfl

namespace TwistData

/-- The twisted object: the same graded space with `φ' g = s g ∘ φ g`, where `s g` scales the
degree `η` part by `D.b g η`. -/
noncomputable def twistObj (D : TwistData α α') (M : Obj α) : Obj α' where
  V := M.V
  grading := M.grading
  internal := M.internal
  φ g := (M.scale (D.b g)).toAddMonoidHom.comp (M.φ g)
  φ_smul g c x := by simp [M.φ_smul]
  φ_grading g ξ x hx := by
    have h1 := M.φ_grading g ξ x hx
    change M.scale (D.b g) (M.φ g x) ∈ M.grading (g • ξ)
    rw [M.scale_of_mem _ h1]
    exact Submodule.smul_mem _ _ h1
  φ_one x := by
    have h : M.scale (D.b 1) = LinearMap.id := M.linearMap_ext fun ξ y hy => by
      rw [M.scale_of_mem _ hy, D.one, Units.val_one, one_smul, LinearMap.id_apply]
    change M.scale (D.b 1) (M.φ 1 x) = x
    rw [M.φ_one, h, LinearMap.id_apply]
  law g h ξ x hx := by
    -- Rewrite the degree `g • h • ξ` as `(g * h) • ξ`, so that the atoms match the goal.
    have hm : g • h • ξ = (g * h) • ξ := (mul_smul g h ξ).symm
    have e := D.law g h ξ
    rw [hm] at e
    have h1 := M.φ_grading h ξ x hx
    have h2 := M.φ_grading g (h • ξ) _ h1
    have h3 := M.φ_grading (g * h) ξ x hx
    change M.scale (D.b g) (M.φ g (M.scale (D.b h) (M.φ h x))) =
      (α' g h ((g * h) • ξ) : L) • M.scale (D.b (g * h)) (M.φ (g * h) x)
    rw [M.scale_of_mem _ h1, M.φ_smul, map_smul, M.scale_of_mem _ h2, M.law g h ξ x hx,
      M.scale_of_mem _ h3]
    simp only [smul_smul]
    congr 1
    linear_combination -e

/-- The underlying map of the twisted object applied to `x` is the scaled map `M.φ g x`. -/
theorem twistObj_φ_apply (D : TwistData α α') (M : Obj α) (g : Γ) (x : M.V) :
    (twistObj D M).φ g x = M.scale (D.b g) (M.φ g x) := rfl

/-- The twisted morphism: the same linear map. -/
def twistMorph (D : TwistData α α') {M N : Obj α} (f : Morph M N) :
    Morph (twistObj D M) (twistObj D N) where
  f := f.f
  graded := f.graded
  comm g x := by
    have hx : f.f (M.φ g x) = N.φ g (f.f x) := f.comm g x
    -- `change` unfolds `twistObj` and `twistMorph`, so that the goal shows the scaled form.
    change f.f (M.scale (D.b g) (M.φ g x)) = N.scale (D.b g) (N.φ g (f.f x))
    rw [M.scale_comm f.f f.graded, hx]

/-- The underlying linear map of a twisted morphism is the linear map of the morphism. -/
@[simp] theorem twistMorph_f (D : TwistData α α') {M N : Obj α} (f : Morph M N) :
    (twistMorph D f).f = f.f := rfl

/-- The twist functor `Obj α ⥤ Obj α'`. -/
noncomputable def twistFunctor (D : TwistData α α') : Obj α ⥤ Obj α' where
  obj := twistObj D
  map f := twistMorph D f
  map_id _ := Morph.ext' rfl
  map_comp _ _ := Morph.ext' rfl

/-- The twist functor sends an object to its twisted object. -/
@[simp] theorem twistFunctor_obj (D : TwistData α α') (M : Obj α) :
    (twistFunctor D).obj M = twistObj D M := rfl

/-- The twist functor sends a morphism to its twisted morphism. -/
@[simp] theorem twistFunctor_map (D : TwistData α α') {M N : Obj α} (f : M ⟶ N) :
    (twistFunctor D).map f = twistMorph D f := rfl

/-- The twist functor is faithful. -/
theorem twistFunctor_faithful (D : TwistData α α') : (twistFunctor D).Faithful where
  map_injective h := by
    -- Equal images give equal underlying maps; `twistMorph` keeps the map `f.f`.
    have h' := congrArg Morph.f h
    exact Morph.ext' h'

/-- The twist functor is full. -/
theorem twistFunctor_full (D : TwistData α α') : (twistFunctor D).Full where
  map_surjective {M N} f := by
    refine ⟨⟨f.f, f.graded, fun g x => ?_⟩, Morph.ext' rfl⟩
    have hc : f.f (M.scale (D.b g) (M.φ g x)) = N.scale (D.b g) (N.φ g (f.f x)) :=
      f.comm g x
    have e1 : f.f (M.φ g x) =
        f.f (M.scale (fun ξ => (D.b g ξ)⁻¹) (M.scale (D.b g) (M.φ g x))) := by
      rw [M.scale_inv (D.b g)]
    have e2 : f.f (M.scale (fun ξ => (D.b g ξ)⁻¹) (M.scale (D.b g) (M.φ g x))) =
        N.scale (fun ξ => (D.b g ξ)⁻¹) (f.f (M.scale (D.b g) (M.φ g x))) :=
      M.scale_comm f.f f.graded _ _
    rw [hc, N.scale_inv (D.b g)] at e2
    exact e1.trans e2

/-- Twisting back the twist of `N` gives an object isomorphic to `N` by the identity map. -/
noncomputable def twistSymmIso (D : TwistData α α') (N : Obj α') :
    (twistFunctor D).obj (twistObj D.symm N) ≅ N where
  hom := ⟨LinearMap.id, fun _ _ h => h, fun g x => by
    change N.scale (D.b g) (N.scale (fun ξ => (D.b g ξ)⁻¹) (N.φ g x)) = N.φ g x
    exact N.scale_scale_inv (D.b g) (N.φ g x)⟩
  inv := ⟨LinearMap.id, fun _ _ h => h, fun g x => by
    change N.φ g x = N.scale (D.b g) (N.scale (fun ξ => (D.b g ξ)⁻¹) (N.φ g x))
    exact (N.scale_scale_inv (D.b g) (N.φ g x)).symm⟩
  hom_inv_id := Morph.ext' rfl
  inv_hom_id := Morph.ext' rfl

/-- The underlying linear map of the forward map of `twistSymmIso` is the identity. -/
@[simp] theorem twistSymmIso_hom_f (D : TwistData α α') (N : Obj α') :
    Morph.f (twistSymmIso D N).hom = LinearMap.id := rfl

/-- The twist functor is an equivalence. Changing the cocycle representative gives an
equivalent category. -/
theorem twistFunctor_isEquivalence (D : TwistData α α') : (twistFunctor D).IsEquivalence where
  faithful := twistFunctor_faithful D
  full := twistFunctor_full D
  essSurj := ⟨fun N => ⟨twistObj D.symm N, ⟨twistSymmIso D N⟩⟩⟩

end TwistData

end TauCeti.GradedSemilinear

end
