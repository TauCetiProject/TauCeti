/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.Framed.Lift
public import TauCeti.RingTheory.Deformation.Restriction

/-!
# Local lifts of framed deformations

Let `ρbar : G →* GL n k` be a residual representation, `T` an index type, in practice a set of
places of a number field, and `ι : H →ₜ* G` a continuous homomorphism, such as the map from the
decomposition group at a place `t ∈ T` to a global Galois group. The *local lift* at `t` of a
`T`-framed lift `(ρ, α)` of `ρbar` is the lift `h ↦ (α t)⁻¹ ρ (ι h) (α t)` of `ρbar ∘ ι`: the
restriction of `ρ` along `ι`, read in the frame `α t`.

The local lift is unchanged by the action `(ρ, α) ↦ (βρβ⁻¹, βα)` of the strict kernel `Γ̂ₙ(A)`,
so it descends to a well-defined lift `TauCeti.Deformation.FramedStrictClass.localLift ι t c`
attached to each `T`-framed deformation `c`. This is the point of the frames: the restriction
`ρ ∘ ι` of a representative changes by strict conjugation when the representative does, so it
determines a strict class of lifts of `ρbar ∘ ι` but no lift, whereas the local lift is a
matrix-valued lift depending only on `c`. Its strict class is the restriction of the strict class
underlying `c` (`TauCeti.Deformation.FramedStrictClass.mk_localLift`).

Local lifts commute with pushforward along morphisms of `C_Λ`, so they are natural transformations
from the functor of `T`-framed deformations of `ρbar` to the lifting functors of the restrictions
`ρbar ∘ ι`. Once these functors are represented, the local lifts at the places of `T` give the ring
map from the local framed lifting rings to the global `T`-framed deformation ring.

## Main definitions

* `TauCeti.Deformation.FramedLift.localLift ι t x`: the local lift `(α t)⁻¹ (ρ ∘ ι) (α t)` of a
  framed lift `x = (ρ, α)` at the index `t`.
* `TauCeti.Deformation.FramedStrictClass.localLift ι t c`: the local lift of a framed deformation.
* `TauCeti.Deformation.framedStrictClassFunctorLocalLift Λ ρbar ι t`: the local lift at `t` as a
  natural transformation from `T`-framed deformations of `ρbar` to lifts of `ρbar ∘ ι`.

## Main results

* `TauCeti.Deformation.FramedLift.localLift_smul`: the local lift of a framed lift is invariant
  under the action of the strict kernel.
* `TauCeti.Deformation.FramedStrictClass.mk_localLift`: the strict class of the local lift of a
  framed deformation is the restriction of its underlying strict class.
* `TauCeti.Deformation.FramedStrictClass.localLift_eq_restrict_normalizeEquiv`: the local lift at
  `t₀` is the restriction of the representative normalised to have frame `1` at `t₀`.
* `TauCeti.Deformation.FramedStrictClass.localLift_comapFrame`: reindexing the frames reindexes the
  local lifts.

## References

* T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), §§3.20–3.23.
* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (II)*, Invent. Math. 178 (2009),
  §4.1.
-/

public section

open CategoryTheory Matrix

universe u v w w' w'' x y

namespace TauCeti.Deformation

open ArtinLocalAlg

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n]
  {G : Type w} [Monoid G] [TopologicalSpace G] {H : Type w'} [Monoid H] [TopologicalSpace H]
  {H' : Type w''} [Monoid H'] [TopologicalSpace H']
  {ρbar : G →* GL n k} {T T' : Type y} {A B : ArtinLocalAlg Λ k}

namespace FramedLift

/-- The *local lift* at the index `t` of a framed lift `x = (ρ, α)` along `ι : H →ₜ* G`: the lift
`h ↦ (α t)⁻¹ ρ (ι h) (α t)` of `ρbar ∘ ι`, the restriction of `ρ` along `ι` read in the frame
`α t`. -/
def localLift (ι : H →ₜ* G) (t : T) (x : FramedLift ρbar T A) : Lift (ρbar.comp (ι : H →* G)) A :=
  x.toLift.framedRestrict ι (x.frame t)

theorem localLift_def (ι : H →ₜ* G) (t : T) (x : FramedLift ρbar T A) :
    x.localLift ι t = x.toLift.framedRestrict ι (x.frame t) :=
  (rfl)

@[simp]
theorem localLift_apply (ι : H →ₜ* G) (t : T) (x : FramedLift ρbar T A) (h : H) :
    x.localLift ι t h = (x.frame t : GL n A.obj.left)⁻¹ * x.toLift (ι h) * x.frame t :=
  Lift.framedRestrict_apply ι x.toLift (x.frame t) h

/-- The local lift of a framed lift is invariant under the action `(ρ, α) ↦ (βρβ⁻¹, βα)` of the
strict kernel. -/
@[simp]
theorem localLift_smul (ι : H →ₜ* G) (t : T) (b : A.strictKernel n) (x : FramedLift ρbar T A) :
    (b • x).localLift ι t = x.localLift ι t :=
  Lift.framedRestrict_smul_mul ι b (x.frame t) x.toLift

/-- Local lifts commute with pushforward along a morphism of `C_Λ`. -/
theorem localLift_map (ι : H →ₜ* G) (t : T) (f : A ⟶ B) (x : FramedLift ρbar T A) :
    (map f x).localLift ι t = (x.localLift ι t).map f :=
  Lift.ext fun _ ↦ by simp

/-- Reindexing the frames along `e : T' → T` reindexes the local lifts. -/
@[simp]
theorem localLift_comapFrame (ι : H →ₜ* G) (e : T' → T) (t : T') (x : FramedLift ρbar T A) :
    (x.comapFrame e).localLift ι t = x.localLift ι (e t) :=
  Lift.ext fun _ ↦ by simp

/-- Restricting a local lift further along `ι' : H' →ₜ* H` gives the local lift along `ι ∘ ι'`. -/
theorem restrict_localLift (ι : H →ₜ* G) (ι' : H' →ₜ* H) (t : T) (x : FramedLift ρbar T A) :
    (x.localLift ι t).restrict ι' = x.localLift (ι.comp ι') t :=
  Lift.ext fun h ↦ by
    rw [Lift.restrict_apply, localLift_apply]
    exact (localLift_apply (ι.comp ι') t x h).symm

/-- At an index where the frame is `1`, the local lift is the restriction of the underlying
lift. -/
theorem localLift_eq_restrict_of_frame_eq_one (ι : H →ₜ* G) {t : T} {x : FramedLift ρbar T A}
    (hx : x.frame t = 1) : x.localLift ι t = x.toLift.restrict ι := by
  rw [localLift_def, hx, Lift.framedRestrict_one]

/-- The local lift at `t₀` is the restriction of the underlying lift of the normalisation at
`t₀`. -/
theorem restrict_toLift_normalize (ι : H →ₜ* G) (t₀ : T) (x : FramedLift ρbar T A) :
    (normalize t₀ x).toLift.restrict ι = x.localLift ι t₀ :=
  Lift.ext fun _ ↦ by simp

/-- Normalising at `t₀` does not change the local lifts at the other indices. -/
@[simp]
theorem localLift_normalize (ι : H →ₜ* G) (t₀ : T) (x : FramedLift ρbar T A)
    (t : {t // t ≠ t₀}) : (normalize t₀ x).localLift ι t = x.localLift ι t.val :=
  Lift.ext fun _ ↦ by simp [mul_assoc]

end FramedLift

namespace FramedStrictClass

/-- The *local lift* at the index `t` of a `T`-framed deformation along `ι : H →ₜ* G`: the local
lift `h ↦ (α t)⁻¹ ρ (ι h) (α t)` of any representative `(ρ, α)`, a lift of `ρbar ∘ ι` that does
not depend on the representative. -/
def localLift (ι : H →ₜ* G) (t : T) :
    FramedStrictClass ρbar T A → Lift (ρbar.comp (ι : H →* G)) A :=
  lift (FramedLift.localLift ι t) fun b x ↦ FramedLift.localLift_smul ι t b x

@[simp]
theorem localLift_mk (ι : H →ₜ* G) (t : T) (x : FramedLift ρbar T A) :
    (mk x).localLift ι t = x.localLift ι t :=
  lift_mk _ _ x

/-- Local lifts of framed deformations commute with pushforward along a morphism of `C_Λ`. -/
theorem localLift_map (ι : H →ₜ* G) (t : T) (f : A ⟶ B) (c : FramedStrictClass ρbar T A) :
    (map f c).localLift ι t = (c.localLift ι t).map f := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  rw [map_mk, localLift_mk, localLift_mk, FramedLift.localLift_map]

/-- The strict class of the local lift of a framed deformation is the restriction of its
underlying strict class: forgetting the frame after taking the local lift is restricting the
unframed deformation. -/
@[simp]
theorem mk_localLift (ι : H →ₜ* G) (t : T) (c : FramedStrictClass ρbar T A) :
    StrictClass.mk (c.localLift ι t) = c.forgetFraming.restrict ι := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  rw [localLift_mk, FramedLift.localLift_def, StrictClass.mk_framedRestrict, forgetFraming_mk]

/-- Reindexing the frames along `e : T' → T` reindexes the local lifts; for an inclusion
`T' ⊆ T`, forgetting the frames outside `T'` keeps the local lifts at the indices of `T'`. -/
@[simp]
theorem localLift_comapFrame (ι : H →ₜ* G) (e : T' → T) (t : T')
    (c : FramedStrictClass ρbar T A) : (c.comapFrame e).localLift ι t = c.localLift ι (e t) := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  simp

/-- Restricting a local lift further along `ι' : H' →ₜ* H` gives the local lift along `ι ∘ ι'`. -/
theorem restrict_localLift (ι : H →ₜ* G) (ι' : H' →ₜ* H) (t : T)
    (c : FramedStrictClass ρbar T A) :
    (c.localLift ι t).restrict ι' = c.localLift (ι.comp ι') t := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  rw [localLift_mk, localLift_mk, FramedLift.restrict_localLift]

/-- The local lift at `t₀` of a framed deformation is the restriction of the underlying lift of
its representative normalised to have frame `1` at `t₀`. -/
theorem localLift_eq_restrict_normalizeEquiv [DecidableEq T] (ι : H →ₜ* G) (t₀ : T)
    (c : FramedStrictClass ρbar T A) :
    c.localLift ι t₀ = (normalizeEquiv t₀ c).toLift.restrict ι := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  rw [localLift_mk, normalizeEquiv_mk, FramedLift.restrict_toLift_normalize]

/-- The local lift at `t ≠ t₀` of a framed deformation is the local lift of the framed lift
obtained by normalising the frame at `t₀`. -/
theorem localLift_eq_localLift_normalizeEquiv [DecidableEq T] (ι : H →ₜ* G) (t₀ : T)
    (t : {t // t ≠ t₀}) (c : FramedStrictClass ρbar T A) :
    c.localLift ι t.val = (normalizeEquiv t₀ c).localLift ι t := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  rw [localLift_mk, normalizeEquiv_mk, FramedLift.localLift_normalize]

/-- With a single frame, the local lift of a framed deformation is the restriction of the lift
corresponding to it under `TauCeti.Deformation.FramedStrictClass.equivLiftOfUnique`. -/
theorem localLift_eq_restrict_equivLiftOfUnique [Unique T] (ι : H →ₜ* G) (t : T)
    (c : FramedStrictClass ρbar T A) :
    c.localLift ι t = (equivLiftOfUnique c).restrict ι := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  rw [Unique.eq_default t, localLift_mk, equivLiftOfUnique_mk]
  exact Lift.ext fun _ ↦ by simp

end FramedStrictClass

section Functor

/- The framed deformation functor of `ρbar` takes values in `Type (max w v x y)` and the lifting
functor of `ρbar ∘ ι` in `Type (max w' v x)`, so the natural transformations below take the index
type `T` and the source `H` of `ι` in the universe of `G`. -/
variable (ρbar) {T T' : Type w}

variable (Λ) in
/-- The local lift at the index `t` along a continuous homomorphism `ι : H →ₜ* G`, as a natural
transformation from the functor of `T`-framed deformations of `ρbar` to the framed lifting functor
of `ρbar ∘ ι`. -/
def framedStrictClassFunctorLocalLift {H : Type w} [Monoid H] [TopologicalSpace H]
    (ι : H →ₜ* G) (t : T) :
    framedStrictClassFunctor Λ ρbar T ⟶ liftFunctor Λ (ρbar.comp (ι : H →* G)) where
  app A := TypeCat.ofHom (FramedStrictClass.localLift ι t)
  naturality A B f := by
    ext c : 3
    exact FramedStrictClass.localLift_map ι t f c

variable (Λ) in
@[simp]
theorem framedStrictClassFunctorLocalLift_app_apply {H : Type w} [Monoid H] [TopologicalSpace H]
    (ι : H →ₜ* G) (t : T) (A : ArtinLocalAlg Λ k) (c : FramedStrictClass ρbar T A) :
    (framedStrictClassFunctorLocalLift Λ ρbar ι t).app A c = c.localLift ι t :=
  (rfl)

variable (Λ) in
/-- Taking local lifts after reindexing the frames along `e : T' → T` is taking the local lift at
the image index. -/
theorem comapFrame_comp_framedStrictClassFunctorLocalLift {H : Type w} [Monoid H]
    [TopologicalSpace H] (ι : H →ₜ* G) (e : T' → T) (t : T') :
    comapFrame Λ ρbar e ≫ framedStrictClassFunctorLocalLift Λ ρbar ι t =
      framedStrictClassFunctorLocalLift Λ ρbar ι (e t) :=
  NatTrans.ext <| funext fun A ↦ ConcreteCategory.hom_ext _ _ fun c ↦ by
    -- `erw`: here `c` has type `(framedStrictClassFunctor Λ ρbar T).obj A`, which `rw` does not
    -- match against the type `FramedStrictClass ρbar T A` in the `_app_apply` lemmas.
    rw [NatTrans.comp_app, types_comp_apply]
    erw [comapFrame_app_apply, framedStrictClassFunctorLocalLift_app_apply,
      framedStrictClassFunctorLocalLift_app_apply]
    exact FramedStrictClass.localLift_comapFrame ι e t c

end Functor

end TauCeti.Deformation
