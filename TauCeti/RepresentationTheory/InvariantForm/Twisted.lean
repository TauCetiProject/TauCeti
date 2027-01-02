/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import TauCeti.RepresentationTheory.Irreducible.Dual
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Twisted invariant pairings of two representations

Let `τ` be an automorphism of a group `G`. A pairing `β` between the spaces of two representations
`σ` and `σ'` of `G` is *`τ`-invariant* if `β (σ g w) (σ' (τ g) w') = β w w'` for all `g`. For
`τ = 1` these are the invariant pairings, and for `τ = 1` and `σ = σ'` the invariant forms of
`TauCeti.Representation.IsInvariantForm`. Let `G` be a subgroup of index two in a larger group and
`τ` the conjugation by an element outside `G`. Then a perfect `τ`-invariant pairing identifies each
of the two representations with the conjugate-dual of the other. A pairing of a finite-dimensional
vector space with another one is perfect exactly when it is nondegenerate.

This file proves Schur's lemma for these pairings. A `τ`-invariant pairing of irreducible
representations is zero or nondegenerate. If a `τ`-invariant pairing identifies the space of an
irreducible representation `σ'` with the dual of that of `σ`, every irreducible representation not
equivalent to `σ'` is paired with `σ` only by zero. If it does so for a representation `σ'` whose
equivariant endomorphisms are scalars, every `τ`-invariant pairing of `σ` with `σ'` is a multiple of
it. In particular, two absolutely irreducible representations, which are finite-dimensional, have at
most one `τ`-invariant pairing, up to scalars.

## Main results

* `Representation.exists_intertwiningMap_of_bijective_flip`: a `τ`-invariant pairing factors by an
  equivariant map through one that identifies its second space with the dual of the first.
* `Representation.eq_zero_of_bijective_flip_of_isEmpty_equiv`: if such a pairing identifies the
  space of an irreducible representation with the dual of that of `σ`, then `σ` is paired
  nontrivially with no other irreducible representation.
* `Representation.exists_eq_smul_of_bijective_flip`: if a `τ`-invariant pairing of `σ` with `σ'`
  identifies the space of `σ'` with the dual of that of `σ`, and the equivariant endomorphisms of
  `σ'` are scalars, every `τ`-invariant pairing of `σ` with `σ'` is a multiple of it.
  `Representation.IsAbsolutelyIrreducible.exists_eq_smul_of_nondegenerate` is the case of a
  nondegenerate pairing with an absolutely irreducible `σ'`.
* `Representation.IsIrreducible.nondegenerate_of_ne_zero`: a nonzero `τ`-invariant pairing of
  irreducible representations is nondegenerate.
* `Representation.IsIrreducible.of_nondegenerate`: a representation with a nondegenerate
  `τ`-invariant pairing with a finite-dimensional irreducible one is irreducible.
* `Representation.apply_apply_eq_zero_of_isEmpty_equiv_right` and
  `Representation.apply_apply_eq_zero_of_isEmpty_equiv_left`: let a `τ`-invariant pairing of `σ`
  with an irreducible `σ'` identify the space of `σ'` with the dual of that of `σ`. For a
  `τ`-invariant pairing of `ρ` with `ρ'`, the images of `σ` in `ρ` are orthogonal to the images in
  `ρ'` of every irreducible representation not equivalent to `σ'`. The second lemma is the
  counterpart in the other argument.
* `Representation.exists_nondegenerate_of_apply_ne_zero`: if the images of two irreducible
  representations are not orthogonal for a `τ`-invariant pairing of `ρ` with `ρ'`, the two have a
  nondegenerate `τ`-invariant pairing.
* `Representation.exists_forall_apply_apply_eq_of_ne_zero`: let a `τ`-invariant pairing of `ρ` with
  a semisimple `ρ'` be left-separating, and let `β` be a `τ`-invariant pairing of `σ` with an
  irreducible `σ'` that identifies the space of `σ'` with the dual of that of `σ`. Then every
  nonzero equivariant map `σ → ρ` has a partner `σ' → ρ'` along which the pairing restricts to `β`.
-/

public section

namespace Representation

variable {k G V V' W W' W'' : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup V'] [Module k V'] [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
  [AddCommGroup W''] [Module k W''] {τ : G ≃* G}
  {σ : Representation k G W} {σ' : Representation k G W'} {σ'' : Representation k G W''}
  {β : W →ₗ[k] W' →ₗ[k] k} {γ : W →ₗ[k] W'' →ₗ[k] k}

/-- The transpose of a `τ`-invariant pairing is `τ⁻¹`-invariant. -/
theorem flip_apply_symm_apply {k G W W' : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid W]
    [Module k W] [AddCommMonoid W'] [Module k W'] {τ : G ≃* G} {σ : Representation k G W}
    {σ' : Representation k G W'} {β : W →ₗ[k] W' →ₗ[k] k}
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w') (g : G)
    (w' : W') (w : W) : β.flip (σ' g w') (σ (τ.symm g) w) = β.flip w' w := by
  simpa using hβ (τ.symm g) w w'

/-- A `τ`-invariant pairing of `σ` with `σ'`, read as an equivariant map from `σ` to the dual of
`σ' ∘ τ`. -/
private def toTwistedDual {k G W W' : Type*} [CommSemiring k] [Group G] [AddCommMonoid W]
    [Module k W] [AddCommMonoid W'] [Module k W'] {τ : G ≃* G} {σ : Representation k G W}
    {σ' : Representation k G W'} {β : W →ₗ[k] W' →ₗ[k] k}
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w') :
    IntertwiningMap σ (Representation.dual (σ'.comp (τ : G →* G))) :=
  ⟨β, fun g ↦ LinearMap.ext₂ fun w w' ↦ by
    simpa [Module.Dual.transpose_apply] using hβ g w (σ' (τ g)⁻¹ w')⟩

/-- The linear map underlying `toTwistedDual` is the pairing itself. This unfolds the definition. -/
private theorem toLinearMap_toTwistedDual {k G W W' : Type*} [CommSemiring k] [Group G]
    [AddCommMonoid W] [Module k W] [AddCommMonoid W'] [Module k W'] {τ : G ≃* G}
    {σ : Representation k G W} {σ' : Representation k G W'} {β : W →ₗ[k] W' →ₗ[k] k}
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w') : (toTwistedDual hβ).toLinearMap = β :=
  rfl

private theorem coe_toTwistedDual {k G W W' : Type*} [CommSemiring k] [Group G]
    [AddCommMonoid W] [Module k W] [AddCommMonoid W'] [Module k W'] {τ : G ≃* G}
    {σ : Representation k G W} {σ' : Representation k G W'} {β : W →ₗ[k] W' →ₗ[k] k}
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w') : ⇑(toTwistedDual hβ) = β := by
  rw [← IntertwiningMap.coe_toLinearMap, toLinearMap_toTwistedDual]

/-- **Factoring `τ`-invariant pairings**: if `β` is a `τ`-invariant pairing between `σ` and `σ'`
that identifies the space of `σ'` with the dual of that of `σ`, then every `τ`-invariant pairing
between `σ` and `σ''` is `(w, w'') ↦ β w (T w'')` for an equivariant map `T : σ'' → σ'`. The
hypothesis on `β` holds if `β` is perfect, so over a field it holds if `β` is nondegenerate and one
of its two spaces is finite-dimensional. It also holds for the evaluation pairing of any
representation with its dual. -/
theorem exists_intertwiningMap_of_bijective_flip {k G W W' W'' : Type*} [CommSemiring k] [Group G]
    [AddCommMonoid W] [Module k W] [AddCommMonoid W'] [Module k W'] [AddCommMonoid W'']
    [Module k W''] {τ : G ≃* G} {σ : Representation k G W} {σ' : Representation k G W'}
    {σ'' : Representation k G W''} {β : W →ₗ[k] W' →ₗ[k] k} {γ : W →ₗ[k] W'' →ₗ[k] k}
    (hb : Function.Bijective β.flip) (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w')
    (hγ : ∀ g w w'', γ (σ g w) (σ'' (τ g) w'') = γ w w'') :
    ∃ T : IntertwiningMap σ'' σ', ∀ w w'', γ w w'' = β w (T w'') := by
  let e := (toTwistedDual (flip_apply_symm_apply hβ)).ofBijective (by rwa [coe_toTwistedDual])
  have he (w') : e w' = β.flip w' := by
    rw [IntertwiningMap.coe_ofBijective, coe_toTwistedDual]
  refine ⟨e.symm.toIntertwiningMap.comp (toTwistedDual (flip_apply_symm_apply hγ)), fun w w'' ↦ ?_⟩
  rw [IntertwiningMap.comp_apply, coe_toTwistedDual, Equiv.coe_toIntertwiningMap,
    ← LinearMap.flip_apply β, ← he, Equiv.apply_symm_apply, LinearMap.flip_apply]

/-- **A representation is paired with at most one irreducible representation**: if `β` is a
`τ`-invariant pairing between `σ` and the irreducible `σ'` that identifies the space of `σ'` with
the dual of that of `σ`, every `τ`-invariant pairing of `σ` with an irreducible representation not
equivalent to `σ'` is zero. -/
theorem eq_zero_of_bijective_flip_of_isEmpty_equiv [σ'.IsIrreducible] [σ''.IsIrreducible]
    [IsEmpty (σ''.Equiv σ')] (hb : Function.Bijective β.flip)
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w')
    (hγ : ∀ g w w'', γ (σ g w) (σ'' (τ g) w'') = γ w w'') : γ = 0 := by
  obtain ⟨T, hT⟩ := exists_intertwiningMap_of_bijective_flip hb hβ hγ
  obtain rfl : T = 0 := Subsingleton.elim _ _
  exact LinearMap.ext₂ fun w w'' ↦ by simp [hT]

/-- **Uniqueness of `τ`-invariant pairings**: let `β` be a `τ`-invariant pairing between `σ` and
`σ'` that identifies the space of `σ'` with the dual of that of `σ`. If the equivariant
endomorphisms of `σ'` are scalars, every `τ`-invariant pairing between `σ` and `σ'` is a multiple of
`β`. Neither representation needs to be irreducible. -/
theorem exists_eq_smul_of_bijective_flip {k G W W' : Type*} [CommSemiring k] [Group G]
    [AddCommMonoid W] [Module k W] [AddCommMonoid W'] [Module k W'] {τ : G ≃* G}
    {σ : Representation k G W} {σ' : Representation k G W'} {β γ : W →ₗ[k] W' →ₗ[k] k}
    (hb : Function.Bijective β.flip)
    (hσ' : Function.Surjective (algebraMap k (IntertwiningMap σ' σ')))
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w')
    (hγ : ∀ g w w', γ (σ g w) (σ' (τ g) w') = γ w w') : ∃ c : k, γ = c • β := by
  obtain ⟨T, hT⟩ := exists_intertwiningMap_of_bijective_flip hb hβ hγ
  obtain ⟨c, rfl⟩ := hσ' T
  exact ⟨c, LinearMap.ext₂ fun w w' ↦ by simp [hT]⟩

/-- **Uniqueness of `τ`-invariant pairings**, for absolutely irreducible representations: if `β` is
a nondegenerate `τ`-invariant pairing between `σ` and the absolutely irreducible, hence
finite-dimensional, `σ'`, every other one is a multiple of `β`. -/
theorem IsAbsolutelyIrreducible.exists_eq_smul_of_nondegenerate {γ : W →ₗ[k] W' →ₗ[k] k}
    (hσ' : σ'.IsAbsolutelyIrreducible)
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w') (hnd : β.Nondegenerate)
    (hγ : ∀ g w w', γ (σ g w) (σ' (τ g) w') = γ w w') : ∃ c : k, γ = c • β :=
  have := hσ'.finiteDimensional
  have hp : β.IsPerfPair := .of_injective' hnd.1.injective hnd.2.flip_injective
  exists_eq_smul_of_bijective_flip hp.bijective_right hσ'.algebraMap_intertwiningMap_surjective hβ
    hγ

/-- A nonzero `τ`-invariant pairing whose left factor is irreducible is left-separating. -/
theorem IsIrreducible.separatingLeft_of_ne_zero (hσ : σ.IsIrreducible)
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w') (h0 : β ≠ 0) : β.SeparatingLeft := by
  have := hσ
  rw [LinearMap.separatingLeft_iff_injective, ← coe_toTwistedDual hβ]
  refine (IsIrreducible.injective_or_eq_zero (toTwistedDual hβ)).resolve_right fun h ↦ h0 ?_
  rw [← toLinearMap_toTwistedDual hβ, h, IntertwiningMap.zero_toLinearMap]

/-- **A nonzero `τ`-invariant pairing of irreducible representations is nondegenerate.** -/
theorem IsIrreducible.nondegenerate_of_ne_zero (hσ : σ.IsIrreducible) (hσ' : σ'.IsIrreducible)
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w') (h0 : β ≠ 0) : β.Nondegenerate :=
  ⟨hσ.separatingLeft_of_ne_zero hβ h0, LinearMap.flip_separatingLeft.1 <|
    hσ'.separatingLeft_of_ne_zero (flip_apply_symm_apply hβ) fun h ↦ h0 <|
      LinearMap.ext₂ fun w w' ↦ by simpa using LinearMap.congr_fun₂ h w' w⟩

/-- **A representation paired nondegenerately with a finite-dimensional irreducible representation
is irreducible**, being dual to it up to `τ`. -/
theorem IsIrreducible.of_nondegenerate [FiniteDimensional k W'] (hσ' : σ'.IsIrreducible)
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w') (hnd : β.Nondegenerate) :
    σ.IsIrreducible := by
  have : β.IsPerfPair := .of_injective' hnd.1.injective hnd.2.flip_injective
  have hb : Function.Bijective (toTwistedDual hβ) := by
    rw [coe_toTwistedDual]
    exact LinearMap.IsPerfPair.bijective_left β
  exact ((toTwistedDual hβ).ofBijective hb).symm.isIrreducible
    ((τ.isIrreducible_comp_equiv_iff σ').2 hσ').dual

/-! ### Restriction to constituents -/

section Orthogonal

variable {ρ : Representation k G V} {ρ' : Representation k G V'} {Φ : V →ₗ[k] V' →ₗ[k] k}

/-- **Constituents that are not paired are orthogonal.** Let `β` be a `τ`-invariant pairing between
`σ` and the irreducible `σ'` that identifies the space of `σ'` with the dual of that of `σ`, and let
`σ''` be irreducible and not equivalent to `σ'`. For a `τ`-invariant pairing of `ρ` with `ρ'`, the
images of the equivariant maps `σ → ρ` are orthogonal to those of the equivariant maps
`σ'' → ρ'`. -/
theorem apply_apply_eq_zero_of_isEmpty_equiv_right [σ'.IsIrreducible] [σ''.IsIrreducible]
    [IsEmpty (σ''.Equiv σ')] (hΦ : ∀ g v v', Φ (ρ g v) (ρ' (τ g) v') = Φ v v')
    (hb : Function.Bijective β.flip) (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w')
    (f : IntertwiningMap σ ρ) (f' : IntertwiningMap σ'' ρ') (w : W) (w'' : W'') :
    Φ (f w) (f' w'') = 0 :=
  LinearMap.congr_fun₂ (eq_zero_of_bijective_flip_of_isEmpty_equiv hb hβ
    (σ'' := σ'') (γ := Φ.compl₁₂ f.toLinearMap f'.toLinearMap) fun g w w'' ↦ by
      simp [f.isIntertwining, f'.isIntertwining, hΦ]) w w''

/-- The counterpart of `Representation.apply_apply_eq_zero_of_isEmpty_equiv_right` in the other
argument: if `β` identifies the space of the irreducible `σ` with the dual of that of `σ'`, and
`σ''` is irreducible and not equivalent to `σ`, the images of the equivariant maps `σ'' → ρ` are
orthogonal to those of the equivariant maps `σ' → ρ'`. -/
theorem apply_apply_eq_zero_of_isEmpty_equiv_left [σ.IsIrreducible] [σ''.IsIrreducible]
    [IsEmpty (σ''.Equiv σ)] (hΦ : ∀ g v v', Φ (ρ g v) (ρ' (τ g) v') = Φ v v')
    (hb : Function.Bijective β) (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w')
    (f : IntertwiningMap σ'' ρ) (f' : IntertwiningMap σ' ρ') (w'' : W'') (w' : W') :
    Φ (f w'') (f' w') = 0 :=
  apply_apply_eq_zero_of_isEmpty_equiv_right (β := β.flip) (flip_apply_symm_apply hΦ)
    (by rwa [LinearMap.flip_flip]) (flip_apply_symm_apply hβ) f' f w' w''

/-- **Constituents that are not orthogonal are paired**: if a `τ`-invariant pairing of `ρ` with `ρ'`
does not vanish on the images of equivariant maps from the irreducible `σ` to `ρ` and from the
irreducible `σ'` to `ρ'`, then `σ` and `σ'` have a nondegenerate `τ`-invariant pairing. -/
theorem exists_nondegenerate_of_apply_ne_zero
    (hΦ : ∀ g v v', Φ (ρ g v) (ρ' (τ g) v') = Φ v v') (hσ : σ.IsIrreducible)
    (hσ' : σ'.IsIrreducible) {f : IntertwiningMap σ ρ} {f' : IntertwiningMap σ' ρ'} {w : W}
    {w' : W'} (h : Φ (f w) (f' w') ≠ 0) :
    ∃ γ : W →ₗ[k] W' →ₗ[k] k, (∀ g w w', γ (σ g w) (σ' (τ g) w') = γ w w') ∧ γ.Nondegenerate := by
  have hγ (g : G) (w : W) (w' : W') : Φ.compl₁₂ f.toLinearMap f'.toLinearMap (σ g w) (σ' (τ g) w') =
      Φ.compl₁₂ f.toLinearMap f'.toLinearMap w w' := by
    simp [f.isIntertwining, f'.isIntertwining, hΦ]
  exact ⟨_, hγ, hσ.nondegenerate_of_ne_zero hσ' hγ fun h0 ↦ h (LinearMap.congr_fun₂ h0 w w')⟩

/-- **Equivariant maps have partners.** Let `Φ` be a left-separating `τ`-invariant pairing of `ρ`
with the semisimple `ρ'`, and `β` a `τ`-invariant pairing of `σ` with the irreducible `σ'` that
identifies the space of `σ'` with the dual of that of `σ`. Then every nonzero equivariant map
`f : σ → ρ` has a partner `f' : σ' → ρ'` such that `Φ` restricts to `β` along `f` and `f'`. -/
theorem exists_forall_apply_apply_eq_of_ne_zero [ρ'.IsSemisimpleRepresentation]
    (hΦ : ∀ g v v', Φ (ρ g v) (ρ' (τ g) v') = Φ v v') (hΦl : Φ.SeparatingLeft)
    (hσ' : σ'.IsIrreducible) (hb : Function.Bijective β.flip)
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w')
    {f : IntertwiningMap σ ρ} (hf : f ≠ 0) :
    ∃ f' : IntertwiningMap σ' ρ', ∀ w w', Φ (f w) (f' w') = β w w' := by
  -- The adjoint `T : ρ' → σ'` of `f` is nonzero, so it is onto and has a section.
  obtain ⟨T, hT⟩ := exists_intertwiningMap_of_bijective_flip (σ'' := ρ')
    (γ := Φ ∘ₗ f.toLinearMap) hb hβ
    fun g w v' ↦ by simp [f.isIntertwining, hΦ]
  have hT0 : T ≠ 0 := by
    rintro rfl
    exact hf <| IntertwiningMap.ext <| LinearMap.ext fun w ↦ hΦl _ fun v' ↦ by simpa using hT w v'
  obtain ⟨f', hf'⟩ := T.exists_comp_eq_id_of_surjective
    ((IsIrreducible.surjective_or_eq_zero T).resolve_right hT0)
  refine ⟨f', fun w w' ↦ (hT w _).trans ?_⟩
  rw [← IntertwiningMap.comp_apply, hf', IntertwiningMap.id_apply]

end Orthogonal

end Representation
