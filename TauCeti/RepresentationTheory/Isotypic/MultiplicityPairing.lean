/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.RepresentationTheory.InvariantForm.Twisted
import TauCeti.RepresentationTheory.Irreducible

/-!
# The pairing of multiplicity spaces induced by an invariant pairing

Let `τ` be an automorphism of a group `G`. A pairing `β` between the spaces of two representations
`σ` and `σ'` of `G` is *`τ`-invariant* if `β (σ g w) (σ' (τ g) w') = β w w'` for all `g`. For
`τ = 1` these are the invariant pairings. By Schur's lemma
(`TauCeti/RepresentationTheory/InvariantForm/Twisted.lean`), if the equivariant endomorphisms of
`σ'` are scalars and `β` is a `τ`-invariant pairing that identifies the space of `σ'` with the dual
of that of `σ`, every `τ`-invariant pairing between `σ` and `σ'` is a multiple of `β`. This holds if
`σ'` is absolutely irreducible and `β` is nondegenerate. Consequently a `τ`-invariant pairing `Φ`
between `ρ` and `ρ'` factors through `β`: there is a pairing `h` of the multiplicity spaces
`Hom_G(σ, ρ)` and `Hom_G(σ', ρ')` with

`Φ (f w) (f' w') = h f f' * β w w'`

(`Representation.multiplicityPairing_mul_apply`). This is `Representation.multiplicityPairing`.

If `ρ` and `ρ'` are semisimple, `σ'` is irreducible and finite-dimensional, and `β` is a
nondegenerate `τ`-invariant pairing, then `h` is nondegenerate when the `τ`-invariant pairing `Φ` is
(`Representation.multiplicityPairing_nondegenerate`). When `Φ` is a `τ`-invariant form on a single
representation `ρ` satisfying the sign condition `Φ v u = b * Φ u (ρ t v)`, for a scalar `b` and an
element `t` of `G`, the form on the multiplicity space of an absolutely irreducible `σ` is symmetric
or alternating (`Representation.multiplicityPairing_isSymm_or_isAlt`). For `t = 1` and `b = 1` the
sign condition says that `Φ` is symmetric; for `t = 1` and `b = -1` it says that `Φ` is
skew-symmetric, which in characteristic different from two means alternating.

## Main definitions

* `Representation.multiplicityPairing`: the pairing of multiplicity spaces.

## Main results

In these statements `Φ` and `β` are `τ`-invariant, except where the invariance is said not to be
needed.

* `Representation.exists_forall_multiplicityPairing_apply` and
  `Representation.multiplicityPairing_eq_zero`: the two cases of the definition, which depend on
  whether `β` takes the value one. No invariance is needed.
* `Representation.multiplicityPairing_mul_apply`: the factorization of `Φ` on the images of
  equivariant maps, if `β` identifies the space of `σ'` with the dual of that of `σ` and the
  equivariant endomorphisms of `σ'` are scalars, and `Representation.eq_multiplicityPairing_iff`:
  under the same hypotheses, it characterizes the pairing.
* `Representation.multiplicityPairing_comm_of_sign`: under these hypotheses on `β` and `σ'`, the
  symmetry of the pairing of multiplicity spaces, from the signs of a form `Φ` on a single
  representation and of the pairing of `σ` with `σ'`. In particular the form on the multiplicity
  space of a self-paired `σ` is symmetric if the two signs agree
  (`Representation.multiplicityPairing_isSymm_of_sign`) and, in characteristic different from two,
  alternating if they are opposite (`Representation.multiplicityPairing_isAlt_of_sign`).
* `Representation.multiplicityPairing_isSymm_or_isAlt`: if a form `Φ` on a single representation
  satisfies the sign condition, the form on the multiplicity space of an absolutely irreducible
  representation is symmetric or alternating, for any form `β`; its invariance is not needed. The
  same holds for a representation whose equivariant endomorphisms are scalars, if `β` is
  `τ`-invariant and identifies its space with its dual
  (`Representation.multiplicityPairing_isSymm_or_isAlt_of_bijective_flip`).
* `Representation.multiplicityPairing_nondegenerate`: a nondegenerate `Φ` between semisimple
  representations induces a nondegenerate pairing of multiplicity spaces, if `σ'` is irreducible and
  finite-dimensional and `β` is nondegenerate.

## References

* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012), §§3 and 4.
-/

public section

open Module

namespace Representation

variable {k G V V' W W' : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup V'] [Module k V'] [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
  {τ : G ≃* G}

/-! ### The pairing of multiplicity spaces -/

section Definition

variable {k G V V' W W' : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  [AddCommMonoid V'] [Module k V'] [AddCommMonoid W] [Module k W] [AddCommMonoid W'] [Module k W']

open Classical in
/-- **The pairing of multiplicity spaces** `Hom_G(σ, ρ)` and `Hom_G(σ', ρ')` induced by a pairing
`Φ` between the spaces of `ρ` and `ρ'` and a pairing `β` between those of `σ` and `σ'`: the value
`Φ (f w) (f' w')` at chosen vectors with `β w w' = 1`, and zero if there are none. In general it
depends on the choice. If `Φ` and `β` are `τ`-invariant, `β` identifies the space of `σ'` with the
dual of that of `σ` and the equivariant endomorphisms of `σ'` are scalars, for instance if `β` is
nondegenerate and `σ'` is absolutely irreducible, it satisfies
`Φ (f w) (f' w') = multiplicityPairing ρ ρ' σ σ' Φ β f f' * β w w'` for all `w` and `w'`
(`Representation.multiplicityPairing_mul_apply`), and then does not depend on the choice of these
vectors. -/
noncomputable def multiplicityPairing (ρ : Representation k G V) (ρ' : Representation k G V')
    (σ : Representation k G W) (σ' : Representation k G W') (Φ : V →ₗ[k] V' →ₗ[k] k)
    (β : W →ₗ[k] W' →ₗ[k] k) : IntertwiningMap σ ρ →ₗ[k] IntertwiningMap σ' ρ' →ₗ[k] k :=
  if h : ∃ p : W × W', β p.fst p.snd = 1 then
    Φ.compl₁₂ ((IntertwiningMap.toLinearMapl σ ρ).flip h.choose.fst)
      ((IntertwiningMap.toLinearMapl σ' ρ').flip h.choose.snd)
  else 0

variable {ρ : Representation k G V} {ρ' : Representation k G V'} {σ : Representation k G W}
  {σ' : Representation k G W'} {Φ : V →ₗ[k] V' →ₗ[k] k} {β : W →ₗ[k] W' →ₗ[k] k}

/-- **The value of the pairing of multiplicity spaces**: if `β` takes the value one, there are
vectors `w` and `w'` with `β w w' = 1`, independent of the equivariant maps `f` and `f'`, such that
the pairing of `f` with `f'` is `Φ (f w) (f' w')`. -/
theorem exists_forall_multiplicityPairing_apply (h : ∃ w w', β w w' = 1) :
    ∃ w w', β w w' = 1 ∧ ∀ (f : IntertwiningMap σ ρ) (f' : IntertwiningMap σ' ρ'),
      multiplicityPairing ρ ρ' σ σ' Φ β f f' = Φ (f w) (f' w') :=
  have h' : ∃ p : W × W', β p.fst p.snd = 1 := Prod.exists.2 h
  ⟨_, _, h'.choose_spec, fun f f' ↦ by
    rw [multiplicityPairing, dite_eq_left h', LinearMap.compl₁₂_apply, LinearMap.flip_apply,
      LinearMap.flip_apply, IntertwiningMap.toLinearMapl_apply, IntertwiningMap.toLinearMapl_apply,
      IntertwiningMap.toLinearMap_apply, IntertwiningMap.toLinearMap_apply]⟩

/-- The pairing of multiplicity spaces is zero if `β` does not take the value one. -/
theorem multiplicityPairing_eq_zero (h : ¬ ∃ w w', β w w' = 1) :
    multiplicityPairing ρ ρ' σ σ' Φ β = 0 :=
  dite_eq_right (mt Prod.exists.1 h)

/-- The pairing of multiplicity spaces induced by the zero pairing of `ρ` with `ρ'` is zero. -/
@[simp]
theorem multiplicityPairing_zero_left : multiplicityPairing ρ ρ' σ σ' 0 β = 0 := by
  by_cases h : ∃ w w', β w w' = 1
  · obtain ⟨_, _, -, hh⟩ := exists_forall_multiplicityPairing_apply (ρ := ρ) (ρ' := ρ') (Φ := 0)
      (σ := σ) (σ' := σ') h
    exact LinearMap.ext₂ fun f f' ↦ by simp [hh]
  · exact multiplicityPairing_eq_zero h

/-- The pairing of multiplicity spaces induced by the zero pairing of `σ` with `σ'` is zero. -/
@[simp]
theorem multiplicityPairing_zero_right : multiplicityPairing ρ ρ' σ σ' Φ 0 = 0 := by
  obtain _ | _ := subsingleton_or_nontrivial k
  · exact LinearMap.ext₂ fun _ _ ↦ Subsingleton.elim _ _
  · exact multiplicityPairing_eq_zero (by simp)

/-- **Isometries preserve the pairings of multiplicity spaces**: if endomorphisms `T` of `ρ` and
`T'` of `ρ'` satisfy `Φ (T v) (T' v') = Φ v v'`, their actions by composition preserve the pairing
between `Hom_G(σ, ρ)` and `Hom_G(σ', ρ')`. -/
theorem multiplicityPairing_comp_comp {T : IntertwiningMap ρ ρ} {T' : IntertwiningMap ρ' ρ'}
    (hT : ∀ v v', Φ (T v) (T' v') = Φ v v') (f : IntertwiningMap σ ρ)
    (f' : IntertwiningMap σ' ρ') :
    multiplicityPairing ρ ρ' σ σ' Φ β (T.comp f) (T'.comp f') =
      multiplicityPairing ρ ρ' σ σ' Φ β f f' := by
  by_cases h : ∃ w w', β w w' = 1
  · obtain ⟨w, w', -, hh⟩ := exists_forall_multiplicityPairing_apply (ρ := ρ) (ρ' := ρ') (Φ := Φ)
      (σ := σ) (σ' := σ') h
    rw [hh, hh, IntertwiningMap.comp_apply, IntertwiningMap.comp_apply, hT]
  · simp [multiplicityPairing_eq_zero h]

end Definition

section MultiplicityPairing

variable {ρ : Representation k G V} {ρ' : Representation k G V'} {σ : Representation k G W}
  {σ' : Representation k G W'} {Φ : V →ₗ[k] V' →ₗ[k] k} {β : W →ₗ[k] W' →ₗ[k] k}

/-- A pairing `β` of `σ` with `σ'` that is right-separating takes the value one, unless the space of
`σ'`, and with it each of its multiplicity spaces, is zero. -/
private theorem exists_apply_apply_eq_one_or_subsingleton (hb : Function.Injective β.flip) :
    (∃ w w', β w w' = 1) ∨ Subsingleton (IntertwiningMap σ' ρ') := by
  refine or_iff_not_imp_left.2 fun h ↦ ?_
  obtain rfl : β = 0 := not_not.1 (mt LinearMap.exists_apply_apply_eq_one_iff.2 h)
  have : Subsingleton W' := ⟨fun _ _ ↦ hb (LinearMap.ext fun _ ↦ by simp)⟩
  exact (IntertwiningMap.toLinearMap_injective σ' ρ').subsingleton

/-- **The factorization of an invariant pairing.** Let `Φ` be a `τ`-invariant pairing between `ρ`
and `ρ'`, and `β` a `τ`-invariant pairing between `σ` and `σ'` that identifies the space of `σ'`
with the dual of that of `σ`. Let the equivariant endomorphisms of `σ'` be scalars. Then
`Φ (f w) (f' w')`, for equivariant maps `f : σ → ρ` and `f' : σ' → ρ'`, is the product of the
pairing of `f` with `f'` and that of `w` with `w'`. The hypotheses on `β` and `σ'` hold if `β` is
nondegenerate and `σ'` is absolutely irreducible. -/
theorem multiplicityPairing_mul_apply (hΦ : ∀ g v v', Φ (ρ g v) (ρ' (τ g) v') = Φ v v')
    (hb : Function.Bijective β.flip)
    (hσ' : Function.Surjective (algebraMap k (IntertwiningMap σ' σ')))
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w') (f : IntertwiningMap σ ρ)
    (f' : IntertwiningMap σ' ρ') (w : W) (w' : W') :
    multiplicityPairing ρ ρ' σ σ' Φ β f f' * β w w' = Φ (f w) (f' w') := by
  obtain ⟨c, hc⟩ := exists_eq_smul_of_bijective_flip hb hσ' hβ
    (γ := Φ.compl₁₂ f.toLinearMap f'.toLinearMap) fun g w w' ↦ by
      simp [f.isIntertwining, f'.isIntertwining, hΦ]
  have hc' (w : W) (w' : W') : Φ (f w) (f' w') = c * β w w' := by
    simpa using LinearMap.congr_fun₂ hc w w'
  obtain rfl | h0 := eq_or_ne β 0
  · simp [hc']
  · obtain ⟨p, q, hpq, hh⟩ := exists_forall_multiplicityPairing_apply (ρ := ρ) (ρ' := ρ') (Φ := Φ)
      (σ := σ) (σ' := σ') (LinearMap.exists_apply_apply_eq_one_iff.2 h0)
    rw [hh, hc', hc', hpq, mul_one]

/-- **The factorization characterizes the pairing of multiplicity spaces**: under the hypotheses of
`Representation.multiplicityPairing_mul_apply`, a pairing `h` of `Hom_G(σ, ρ)` with `Hom_G(σ', ρ')`
is the one induced by `Φ` and `β` exactly when `h f f' * β w w' = Φ (f w) (f' w')`. -/
theorem eq_multiplicityPairing_iff (hΦ : ∀ g v v', Φ (ρ g v) (ρ' (τ g) v') = Φ v v')
    (hb : Function.Bijective β.flip)
    (hσ' : Function.Surjective (algebraMap k (IntertwiningMap σ' σ')))
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w')
    {h : IntertwiningMap σ ρ →ₗ[k] IntertwiningMap σ' ρ' →ₗ[k] k} :
    h = multiplicityPairing ρ ρ' σ σ' Φ β ↔
      ∀ f f' w w', h f f' * β w w' = Φ (f w) (f' w') := by
  have hfac := multiplicityPairing_mul_apply hΦ hb hσ' hβ
  refine ⟨fun hh ↦ hh ▸ hfac, fun hh ↦ LinearMap.ext₂ fun f f' ↦ ?_⟩
  obtain ⟨p, q, hpq⟩ | _ := exists_apply_apply_eq_one_or_subsingleton (σ' := σ') (ρ' := ρ')
    hb.injective
  · simpa [hpq] using (hh f f' p q).trans (hfac f f' p q).symm
  · simp [Subsingleton.elim f' 0]

/-- **The symmetry of the pairing of multiplicity spaces.** Let `Φ` be a `τ`-invariant form on
`ρ` with `Φ v u = b * Φ u (ρ t v)`, and `β` a `τ`-invariant pairing between `σ` and `σ'` that
identifies the space of `σ'` with the dual of that of `σ`. Let the equivariant endomorphisms of `σ'`
be scalars. If `β'` is a pairing in the other order with `b * β w (σ' t w') = ε * β' w' w`, then the
pairings of multiplicity spaces satisfy `h' f' f = ε * h f f'`. For `σ = σ'` and `β = β'` the form
on `Hom_G(σ, ρ)` is therefore symmetric if the signs of `Φ` and `β` agree, that is for `ε = 1`. If
they are opposite, that is for `ε = -1`, it is skew-symmetric, and so alternating in characteristic
different from two. -/
theorem multiplicityPairing_comm_of_sign {Φ : LinearMap.BilinForm k V}
    {β' : W' →ₗ[k] W →ₗ[k] k} (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v')
    {b : k} {t : G} (hs : ∀ u v, Φ v u = b * Φ u (ρ t v)) (hb : Function.Bijective β.flip)
    (hσ' : Function.Surjective (algebraMap k (IntertwiningMap σ' σ')))
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w')
    {ε : k} (hε : ∀ w w', b * β w (σ' t w') = ε * β' w' w)
    (f : IntertwiningMap σ ρ) (f' : IntertwiningMap σ' ρ) :
    multiplicityPairing ρ ρ σ' σ Φ β' f' f = ε * multiplicityPairing ρ ρ σ σ' Φ β f f' := by
  have hfac := multiplicityPairing_mul_apply hΦ hb hσ' hβ f f'
  obtain ⟨p, q, hp⟩ | _ := exists_apply_apply_eq_one_or_subsingleton (σ' := σ') (ρ' := ρ)
    hb.injective
  swap
  · simp [Subsingleton.elim f' 0]
  obtain rfl | h0 := eq_or_ne β' 0
  · -- Then `b = 0`, and hence `Φ = 0`.
    obtain ⟨w', hw'⟩ := (σ'.apply_bijective t).surjective q
    have hw : β p (σ' t w') = 1 := by rwa [hw']
    have hb0 : b = 0 := by simpa [hw] using hε p w'
    have h : multiplicityPairing ρ ρ σ σ' Φ β f f' = 0 := by
      simpa [hw, hs (f' _), hb0] using hfac p (σ' t w')
    simp [h]
  · obtain ⟨w', w, hw, hh⟩ := exists_forall_multiplicityPairing_apply (ρ := ρ) (ρ' := ρ) (Φ := Φ)
      (σ := σ') (σ' := σ) (LinearMap.exists_apply_apply_eq_one_iff.2 h0)
    rw [hh, hs, ← f'.isIntertwining, ← hfac]
    linear_combination multiplicityPairing ρ ρ σ σ' Φ β f f' * (hε w w' + ε * hw)

/-- **The form on the multiplicity space of a self-dual representation with scalar endomorphisms is
symmetric or alternating**, for a `τ`-invariant form `Φ` on `ρ` with `Φ v u = b * Φ u (ρ t v)` and a
`τ`-invariant form `β` that identifies the space of `σ` with its dual. For an absolutely irreducible
`σ` nothing needs to be assumed of `β`
(`Representation.multiplicityPairing_isSymm_or_isAlt`). -/
theorem multiplicityPairing_isSymm_or_isAlt_of_bijective_flip {Φ : LinearMap.BilinForm k V}
    {β : LinearMap.BilinForm k W} (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v')
    {b : k} {t : G} (hs : ∀ u v, Φ v u = b * Φ u (ρ t v))
    (hb : Function.Bijective (LinearMap.flip β))
    (hσ : Function.Surjective (algebraMap k (IntertwiningMap σ σ)))
    (hβ : ∀ g w w', β (σ g w) (σ (τ g) w') = β w w') :
    LinearMap.BilinForm.IsSymm (multiplicityPairing ρ ρ σ σ Φ β) ∨
      LinearMap.BilinForm.IsAlt (multiplicityPairing ρ ρ σ σ Φ β) := by
  obtain ⟨w', w, hw⟩ | _ := exists_apply_apply_eq_one_or_subsingleton (σ' := σ) (ρ' := ρ)
    hb.injective
  swap
  · exact .inr fun f ↦ by simp [Subsingleton.elim f 0]
  set h := multiplicityPairing ρ ρ σ σ Φ β with hh
  have hfac := multiplicityPairing_mul_apply hΦ hb hσ hβ
  -- Exchanging the two arguments multiplies `h` by a constant `c`.
  obtain ⟨c, hc⟩ : ∃ c, ∀ f f', h f' f = c * h f f' := ⟨b * β w (σ t w'), fun f f' ↦ by
    rw [← mul_one (h f' f), ← hw, hh, hfac, hs, ← f'.isIntertwining, ← hfac]
    ring⟩
  by_cases h1 : c = 1
  · exact .inl ⟨fun f f' ↦ by simpa [h1] using hc f' f⟩
  · -- Exchanging them twice gives `h f f = c * h f f`, so `h f f = 0` for `c ≠ 1`.
    refine .inr fun f ↦ ?_
    have := hc f f
    exact (mul_eq_zero.1 (by linear_combination this : (1 - c) * h f f = 0)).resolve_left
      (sub_ne_zero.2 (Ne.symm h1))

/-- **The form on the multiplicity space of an absolutely irreducible representation is symmetric
or alternating**, for a `τ`-invariant form `Φ` on `ρ` with `Φ v u = b * Φ u (ρ t v)`, over a field
of any characteristic. Nothing is assumed of `β`: for every `β` the form is a multiple of the one
defined by a nondegenerate `τ`-invariant pairing of `σ` with itself, or zero. -/
theorem multiplicityPairing_isSymm_or_isAlt {Φ : LinearMap.BilinForm k V}
    (β : LinearMap.BilinForm k W) (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v')
    {b : k} {t : G} (hs : ∀ u v, Φ v u = b * Φ u (ρ t v)) (hσ : σ.IsAbsolutelyIrreducible) :
    LinearMap.BilinForm.IsSymm (multiplicityPairing ρ ρ σ σ Φ β) ∨
      LinearMap.BilinForm.IsAlt (multiplicityPairing ρ ρ σ σ Φ β) := by
  obtain rfl | h := eq_or_ne β 0
  · exact .inl ⟨fun f f' ↦ by simp⟩
  obtain ⟨p, q, -, hh⟩ := exists_forall_multiplicityPairing_apply (ρ := ρ) (ρ' := ρ) (Φ := Φ)
    (σ := σ) (σ' := σ) (LinearMap.exists_apply_apply_eq_one_iff.2 h)
  by_cases h0 : ∀ (f f' : IntertwiningMap σ ρ) w w', Φ (f w) (f' w') = 0
  · exact .inl ⟨fun f f' ↦ by simp [hh, h0]⟩
  push Not at h0
  obtain ⟨_, _, _, _, h0⟩ := h0
  -- So `σ` is paired with itself by a restriction `γ` of `Φ`.
  obtain ⟨γ, hγ, hγn⟩ := exists_nondegenerate_of_apply_ne_zero hΦ hσ.isIrreducible
    hσ.isIrreducible h0
  have := hσ.finiteDimensional
  have hp : γ.IsPerfPair := .of_injective hγn.1.injective hγn.2.flip_injective
  have hend := hσ.algebraMap_intertwiningMap_surjective
  have hfac (f f') : multiplicityPairing ρ ρ σ σ Φ β f f' =
      multiplicityPairing ρ ρ σ σ Φ γ f f' * γ p q :=
    (hh f f').trans (multiplicityPairing_mul_apply hΦ hp.bijective_right hend hγ f f' p q).symm
  refine (multiplicityPairing_isSymm_or_isAlt_of_bijective_flip hΦ hs hp.bijective_right hend
    hγ).imp (fun H ↦ ⟨fun f f' ↦ ?_⟩) fun H f ↦ ?_
  · rw [hfac, hfac, H.eq f f']
  · rw [hfac, H.self_eq_zero, zero_mul]

/-- **The form on the multiplicity space of a self-dual representation of the same sign is
symmetric**: the `τ`-invariant form `Φ` on `ρ` has sign `b`, that is `Φ v u = b * Φ u (ρ t v)`, and
the `τ`-invariant self-pairing `β` of `σ`, which identifies its space with its dual, satisfies the
same sign condition. The equivariant endomorphisms of `σ` are assumed to be scalars, as they are if
`σ` is absolutely irreducible. -/
theorem multiplicityPairing_isSymm_of_sign {Φ : LinearMap.BilinForm k V}
    {β : LinearMap.BilinForm k W} (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v')
    {b : k} {t : G} (hs : ∀ u v, Φ v u = b * Φ u (ρ t v))
    (hb : Function.Bijective (LinearMap.flip β))
    (hσ : Function.Surjective (algebraMap k (IntertwiningMap σ σ)))
    (hβ : ∀ g w w', β (σ g w) (σ (τ g) w') = β w w')
    (hε : ∀ w w', β w' w = b * β w (σ t w')) :
    LinearMap.BilinForm.IsSymm (multiplicityPairing ρ ρ σ σ Φ β) :=
  ⟨fun f f' ↦ by
    simpa using multiplicityPairing_comm_of_sign hΦ hs hb hσ hβ (β' := β) (ε := 1)
      (fun w w' ↦ by rw [one_mul, hε w w']) f' f⟩

/-- **The form on the multiplicity space of a self-dual representation of the opposite sign is
alternating**, in characteristic different from two: the `τ`-invariant form `Φ` on `ρ` has sign `b`,
that is `Φ v u = b * Φ u (ρ t v)`, and the `τ`-invariant self-pairing `β` of `σ`, which identifies
its space with its dual, satisfies the sign condition for `-b`. The equivariant endomorphisms of `σ`
are assumed to be scalars, as they are if `σ` is absolutely irreducible. -/
theorem multiplicityPairing_isAlt_of_sign [NeZero (2 : k)] {Φ : LinearMap.BilinForm k V}
    {β : LinearMap.BilinForm k W} (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v')
    {b : k} {t : G} (hs : ∀ u v, Φ v u = b * Φ u (ρ t v))
    (hb : Function.Bijective (LinearMap.flip β))
    (hσ : Function.Surjective (algebraMap k (IntertwiningMap σ σ)))
    (hβ : ∀ g w w', β (σ g w) (σ (τ g) w') = β w w')
    (hε : ∀ w w', β w' w = -b * β w (σ t w')) :
    LinearMap.BilinForm.IsAlt (multiplicityPairing ρ ρ σ σ Φ β) := fun f ↦ by
  have h := multiplicityPairing_comm_of_sign hΦ hs hb hσ hβ (β' := β) (ε := -1)
    (fun w w' ↦ by rw [hε w w']; ring) f f
  exact (mul_eq_zero.1 (by linear_combination h :
    (2 : k) * multiplicityPairing ρ ρ σ σ Φ β f f = 0)).resolve_left two_ne_zero

/-- **The pairing of multiplicity spaces is nondegenerate.** Let `Φ` be a nondegenerate
`τ`-invariant pairing between the semisimple representations `ρ` and `ρ'`, and `β` a nondegenerate
`τ`-invariant pairing between `σ` and the finite-dimensional irreducible `σ'`. Then the induced
pairing between `Hom_G(σ, ρ)` and `Hom_G(σ', ρ')` is nondegenerate. -/
theorem multiplicityPairing_nondegenerate [ρ.IsSemisimpleRepresentation]
    [ρ'.IsSemisimpleRepresentation] [FiniteDimensional k W']
    (hΦ : ∀ g v v', Φ (ρ g v) (ρ' (τ g) v') = Φ v v') (hΦnd : Φ.Nondegenerate)
    (hσ' : σ'.IsIrreducible) (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w')
    (hnd : β.Nondegenerate) : (multiplicityPairing ρ ρ' σ σ' Φ β).Nondegenerate := by
  have : FiniteDimensional k W := .of_injective β hnd.1.injective
  have hp : β.IsPerfPair := .of_injective hnd.1.injective hnd.2.flip_injective
  have hσ := hσ'.of_nondegenerate hβ hnd
  have := hσ.nontrivial
  obtain ⟨p, q, hpq, hh⟩ := exists_forall_multiplicityPairing_apply (ρ := ρ) (ρ' := ρ') (Φ := Φ)
    (σ := σ) (σ' := σ') (LinearMap.exists_apply_apply_eq_one_iff.2 hnd.1.ne_zero)
  constructor
  · refine fun f hf ↦ by_contra fun hf0 ↦ ?_
    obtain ⟨f', hf'⟩ := exists_forall_apply_apply_eq_of_ne_zero hΦ hΦnd.1 hσ' hp.bijective_right
      hβ hf0
    exact one_ne_zero (hpq.symm.trans ((hf' p q).symm.trans ((hh f f').symm.trans (hf f'))))
  · refine fun f' hf' ↦ by_contra fun hf0 ↦ ?_
    obtain ⟨f, hf⟩ := exists_forall_apply_apply_eq_of_ne_zero (flip_apply_symm_apply hΦ)
      (LinearMap.flip_separatingLeft.2 hΦnd.2) hσ hp.flip.bijective_right
      (flip_apply_symm_apply hβ) hf0
    exact one_ne_zero (hpq.symm.trans ((hf q p).symm.trans ((hh f f').symm.trans (hf' f))))

end MultiplicityPairing

end Representation
