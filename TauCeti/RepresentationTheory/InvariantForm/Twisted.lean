/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Irreducible.Absolute
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import TauCeti.RepresentationTheory.Irreducible.Dual

/-!
# Twisted invariant pairings of two representations

Let `τ` be an automorphism of a group `G`. A pairing `β` between the spaces of two representations
`σ` and `σ'` of `G` is *`τ`-invariant* if `β (σ g w) (σ' (τ g) w') = β w w'` for all `g`. For
`τ = 1` these are the invariant pairings, and for `τ = 1` and `σ = σ'` the invariant forms of
`TauCeti.Representation.IsInvariantForm`. For a subgroup `G` of index two in a larger group and
`τ` the conjugation by an element outside `G`, they are the pairings that make representations of
`G` conjugate-dual to each other.

This file proves Schur's lemma for these pairings. A `τ`-invariant pairing of irreducible
representations is zero or nondegenerate, an irreducible representation is paired nontrivially with
at most one irreducible representation, and two absolutely irreducible representations have at most
one `τ`-invariant pairing, up to scalars.

## Main results

* `Representation.exists_intertwiningMap_of_nondegenerate`: a `τ`-invariant pairing factors
  through a nondegenerate one by an equivariant map.
* `Representation.eq_zero_of_nondegenerate_of_isEmpty_equiv`: an irreducible representation is
  paired nontrivially with at most one irreducible representation.
* `Representation.IsAbsolutelyIrreducible.exists_eq_smul_of_nondegenerate`: uniqueness of
  `τ`-invariant pairings up to scalars.
* `Representation.IsIrreducible.nondegenerate_of_ne_zero`: a nonzero `τ`-invariant pairing of
  irreducible representations is nondegenerate.
* `Representation.IsIrreducible.of_nondegenerate`: a representation paired nondegenerately with a
  finite-dimensional irreducible one is irreducible.
* `Representation.apply_apply_eq_zero_of_isEmpty_equiv_right` and
  `Representation.apply_apply_eq_zero_of_isEmpty_equiv_left`: for a `τ`-invariant pairing of two
  representations, the images of irreducible representations that are not paired with each other
  are orthogonal.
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

/-- **A `τ`-invariant pairing factors through a nondegenerate one**: if `β` is a nondegenerate
`τ`-invariant pairing between `σ` and the finite-dimensional `σ'`, then every `τ`-invariant
pairing between `σ` and `σ''` is `(w, w'') ↦ β w (T w'')` for an equivariant map `T : σ'' → σ'`. -/
theorem exists_intertwiningMap_of_nondegenerate [FiniteDimensional k W']
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w') (hnd : β.Nondegenerate)
    (hγ : ∀ g w w'', γ (σ g w) (σ'' (τ g) w'') = γ w w'') :
    ∃ T : IntertwiningMap σ'' σ', ∀ w w'', γ w w'' = β w (T w'') := by
  have : β.IsPerfPair := .of_injective' hnd.1.injective hnd.2.flip_injective
  let T : W'' →ₗ[k] W' := β.flip.toPerfPair.symm.toLinearMap ∘ₗ γ.flip
  have hT (w : W) (w'' : W'') : β w (T w'') = γ w w'' := by simp [T]
  refine ⟨⟨T, fun g ↦ LinearMap.ext fun w'' ↦ ?_⟩, fun w w'' ↦ (hT w w'').symm⟩
  obtain ⟨g, rfl⟩ := τ.surjective g
  refine sub_eq_zero.1 (hnd.2 _ fun w ↦ ?_)
  obtain ⟨w, rfl⟩ := (σ.apply_bijective g).surjective w
  rw [map_sub, sub_eq_zero]
  exact (hT _ _).trans ((hγ _ _ _).trans ((hT _ _).symm.trans (hβ _ _ _).symm))

/-- **An irreducible representation is paired with at most one irreducible representation**: if
`β` is a nondegenerate `τ`-invariant pairing between `σ` and the irreducible `σ'`, every
`τ`-invariant pairing of `σ` with an irreducible representation not equivalent to `σ'` is zero. -/
theorem eq_zero_of_nondegenerate_of_isEmpty_equiv [FiniteDimensional k W'] [σ'.IsIrreducible]
    [σ''.IsIrreducible] [IsEmpty (σ''.Equiv σ')]
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w') (hnd : β.Nondegenerate)
    (hγ : ∀ g w w'', γ (σ g w) (σ'' (τ g) w'') = γ w w'') : γ = 0 := by
  obtain ⟨T, hT⟩ := exists_intertwiningMap_of_nondegenerate hβ hnd hγ
  obtain rfl : T = 0 := Subsingleton.elim _ _
  exact LinearMap.ext₂ fun w w'' ↦ by simp [hT]

/-- **Uniqueness of `τ`-invariant pairings**: if `β` is a nondegenerate `τ`-invariant pairing
between `σ` and the absolutely irreducible `σ'`, every other one is a multiple of `β`. -/
theorem IsAbsolutelyIrreducible.exists_eq_smul_of_nondegenerate {γ : W →ₗ[k] W' →ₗ[k] k}
    (hσ' : σ'.IsAbsolutelyIrreducible)
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w') (hnd : β.Nondegenerate)
    (hγ : ∀ g w w', γ (σ g w) (σ' (τ g) w') = γ w w') : ∃ c : k, γ = c • β := by
  have := hσ'.finiteDimensional
  obtain ⟨T, hT⟩ := exists_intertwiningMap_of_nondegenerate hβ hnd hγ
  obtain ⟨c, hc⟩ := exists_smul_eq_of_commute_of_span_range_eq_top hσ'.span_range_eq_top
    (f := T.toLinearMap) T.isIntertwining'
  refine ⟨c, LinearMap.ext₂ fun w w' ↦ ?_⟩
  rw [hT, ← IntertwiningMap.toLinearMap_apply, ← hc]
  simp

/-- A nonzero `τ`-invariant pairing whose left factor is irreducible is left-separating. -/
theorem IsIrreducible.separatingLeft_of_ne_zero (hσ : σ.IsIrreducible)
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w') (h0 : β ≠ 0) : β.SeparatingLeft := by
  -- Read as a map from `W` to the dual of `W'`, `β` is equivariant for the dual of `σ' ∘ τ`.
  let σ'' : Representation k G W' := σ'.comp τ.toMonoidHom
  let f : IntertwiningMap σ σ''.dual := ⟨β, fun g ↦ LinearMap.ext₂ fun w w' ↦ by
    simpa [σ'', Module.Dual.transpose_apply] using hβ g w (σ' (τ g)⁻¹ w')⟩
  exact LinearMap.separatingLeft_iff_injective.2 <|
    (IsIrreducible.injective_or_eq_zero f).resolve_right fun h ↦
      h0 (congrArg IntertwiningMap.toLinearMap h)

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
  let σ'' : Representation k G W' := σ'.comp τ.toMonoidHom
  have : IsIrreducible (σ''.comp τ.symm.toMonoidHom) := by
    rwa [show σ''.comp τ.symm.toMonoidHom = σ' from MonoidHom.ext fun g ↦ by simp [σ'']]
  have hσ'' : σ''.IsIrreducible := .of_comp τ.symm.toMonoidHom
  refine isIrreducible_of_linearEquiv β.toPerfPair.symm (fun g φ ↦ ?_) hσ''.dual
  obtain ⟨w, rfl⟩ := β.toPerfPair.surjective φ
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
  ext w'
  simpa [σ'', Module.Dual.transpose_apply] using (hβ g w (σ' (τ g)⁻¹ w')).symm

/-! ### Orthogonality -/

section Orthogonal

variable {ρ : Representation k G V} {ρ' : Representation k G V'} {Φ : V →ₗ[k] V' →ₗ[k] k}

/-- **Constituents that are not paired are orthogonal.** Let `β` be a nondegenerate `τ`-invariant
pairing between `σ` and the irreducible `σ'`, and let `σ''` be irreducible and not equivalent to
`σ'`. For a `τ`-invariant pairing of `ρ` with `ρ'`, the images of the equivariant maps `σ → ρ` are
orthogonal to those of the equivariant maps `σ'' → ρ'`. -/
theorem apply_apply_eq_zero_of_isEmpty_equiv_right [FiniteDimensional k W'] [σ'.IsIrreducible]
    [σ''.IsIrreducible] [IsEmpty (σ''.Equiv σ')]
    (hΦ : ∀ g v v', Φ (ρ g v) (ρ' (τ g) v') = Φ v v')
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w') (hnd : β.Nondegenerate)
    (f : IntertwiningMap σ ρ) (f' : IntertwiningMap σ'' ρ') (w : W) (w'' : W'') :
    Φ (f w) (f' w'') = 0 :=
  LinearMap.congr_fun₂ (eq_zero_of_nondegenerate_of_isEmpty_equiv hβ hnd
    (σ'' := σ'') (γ := Φ.compl₁₂ f.toLinearMap f'.toLinearMap) fun g w w'' ↦ by
      simp [f.isIntertwining, f'.isIntertwining, hΦ]) w w''

/-- The counterpart of `Representation.apply_apply_eq_zero_of_isEmpty_equiv_right` in the other
argument: if `σ''` is irreducible and not equivalent to the irreducible `σ`, the images of the
equivariant maps `σ'' → ρ` are orthogonal to those of the equivariant maps `σ' → ρ'`. -/
theorem apply_apply_eq_zero_of_isEmpty_equiv_left [FiniteDimensional k W] [σ.IsIrreducible]
    [σ''.IsIrreducible] [IsEmpty (σ''.Equiv σ)]
    (hΦ : ∀ g v v', Φ (ρ g v) (ρ' (τ g) v') = Φ v v')
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w') (hnd : β.Nondegenerate)
    (f : IntertwiningMap σ'' ρ) (f' : IntertwiningMap σ' ρ') (w'' : W'') (w' : W') :
    Φ (f w'') (f' w') = 0 :=
  apply_apply_eq_zero_of_isEmpty_equiv_right (flip_apply_symm_apply hΦ) (flip_apply_symm_apply hβ)
    (LinearMap.flip_nondegenerate.2 hnd) f' f w' w''

end Orthogonal

end Representation
