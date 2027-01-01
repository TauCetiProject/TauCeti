/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import TauCeti.RepresentationTheory.InvariantForm.Twisted
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# The pairing of multiplicity spaces induced by an invariant pairing

Let `τ` be an automorphism of a group `G`. A pairing `β` between the spaces of two representations
`σ` and `σ'` of `G` is *`τ`-invariant* if `β (σ g w) (σ' (τ g) w') = β w w'` for all `g`. For
`τ = 1` these are the invariant pairings. By Schur's lemma
(`TauCeti/RepresentationTheory/InvariantForm/Twisted.lean`), two absolutely irreducible
representations have at most one `τ`-invariant pairing, up to scalars. Consequently a `τ`-invariant
pairing `Φ` between `ρ` and `ρ'` factors on isotypic components: if `σ'` is absolutely irreducible
and `β` is a nondegenerate `τ`-invariant pairing between `σ` and `σ'`, there is a pairing `h` of the
multiplicity spaces `Hom_G(σ, ρ)` and `Hom_G(σ', ρ')` with

`Φ (f w) (f' w') = h f f' * β w w'`

(`Representation.multiplicityPairing_mul_apply`). This is `Representation.multiplicityPairing`. If
moreover `ρ` and `ρ'` are semisimple, it is nondegenerate when `Φ` is
(`Representation.multiplicityPairing_nondegenerate`). When `Φ` is a form on a single
representation satisfying the sign condition `Φ v u = b * Φ u (ρ t v)`, for a scalar `b` and an
element `t` of `G`, the form on the multiplicity space of an absolutely irreducible `σ` is symmetric
or alternating (`Representation.multiplicityPairing_isSymm_or_isAlt`). For `t = 1` and `b = 1` the
sign condition says that `Φ` is symmetric; for `t = 1` and `b = -1` it says that `Φ` is
skew-symmetric, which in characteristic different from two means alternating.

## Main definitions

* `Representation.multiplicityPairing`: the pairing of multiplicity spaces.

## Main results

* `Representation.multiplicityPairing_mul_apply`: the factorization of `Φ` on isotypic components,
  and `Representation.eq_multiplicityPairing_iff`: it characterizes the pairing.
* `Representation.multiplicityPairing_comm_of_sign`: the symmetry of the pairing of multiplicity
  spaces, from the signs of `Φ` and of the pairing of irreducible representations. In particular
  the form on the multiplicity space of a self-paired `σ` is symmetric if the two signs agree
  (`Representation.multiplicityPairing_isSymm_of_sign`) and, in characteristic different from two,
  alternating if they are opposite (`Representation.multiplicityPairing_isAlt_of_sign`).
* `Representation.multiplicityPairing_nondegenerate`: a nondegenerate `Φ` between semisimple
  representations induces nondegenerate pairings of multiplicity spaces.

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
depends on the choice. If `Φ` and `β` are `τ`-invariant, `β` is nondegenerate and `σ'` is absolutely
irreducible, it satisfies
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

/-- The pairing of multiplicity spaces is the value of `Φ` at a pair of vectors independent of the
equivariant maps. -/
private theorem exists_forall_multiplicityPairing_apply (h : ∃ p : W × W', β p.fst p.snd = 1) :
    ∃ w w', β w w' = 1 ∧ ∀ (f : IntertwiningMap σ ρ) (f' : IntertwiningMap σ' ρ'),
      multiplicityPairing ρ ρ' σ σ' Φ β f f' = Φ (f w) (f' w') :=
  ⟨_, _, h.choose_spec, fun f f' ↦ by rw [multiplicityPairing, dite_eq_left h]; rfl⟩

private theorem multiplicityPairing_eq_zero (h : ¬ ∃ p : W × W', β p.fst p.snd = 1) :
    multiplicityPairing ρ ρ' σ σ' Φ β = 0 :=
  dite_eq_right h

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
  by_cases h : ∃ p : W × W', β p.fst p.snd = 1
  · obtain ⟨w, w', -, hh⟩ := exists_forall_multiplicityPairing_apply (ρ := ρ) (ρ' := ρ') (Φ := Φ)
      (σ := σ) (σ' := σ') h
    rw [hh, hh]
    exact hT _ _
  · simp [multiplicityPairing_eq_zero h]

end Definition

section MultiplicityPairing

variable {ρ : Representation k G V} {ρ' : Representation k G V'} {σ : Representation k G W}
  {σ' : Representation k G W'} {Φ : V →ₗ[k] V' →ₗ[k] k} {β : W →ₗ[k] W' →ₗ[k] k}

/-- A pairing over a field takes the value one exactly when it is nonzero. -/
private theorem exists_apply_apply_eq_one_iff : (∃ p : W × W', β p.fst p.snd = 1) ↔ β ≠ 0 := by
  constructor
  · rintro ⟨p, hp⟩ rfl
    simp at hp
  · intro h
    obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 h
    obtain ⟨w', hw'⟩ := LinearMap.surjective_iff_ne_zero.2 hw 1
    exact ⟨(w, w'), hw'⟩

/-- **The factorization of an invariant pairing on isotypic components.** Let `Φ` be a
`τ`-invariant pairing between `ρ` and `ρ'`, and `β` a nondegenerate `τ`-invariant pairing between
`σ` and the absolutely irreducible `σ'`. Then `Φ (f w) (f' w')`, for equivariant maps `f : σ → ρ`
and `f' : σ' → ρ'`, is the product of the pairing of `f` with `f'` and that of `w` with `w'`. -/
theorem multiplicityPairing_mul_apply (hΦ : ∀ g v v', Φ (ρ g v) (ρ' (τ g) v') = Φ v v')
    (hσ' : σ'.IsAbsolutelyIrreducible) (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w')
    (hnd : β.Nondegenerate) (f : IntertwiningMap σ ρ) (f' : IntertwiningMap σ' ρ') (w : W)
    (w' : W') :
    multiplicityPairing ρ ρ' σ σ' Φ β f f' * β w w' = Φ (f w) (f' w') := by
  obtain ⟨c, hc⟩ := hσ'.exists_eq_smul_of_nondegenerate hβ hnd
    (γ := Φ.compl₁₂ f.toLinearMap f'.toLinearMap) fun g w w' ↦ by
      simp [f.isIntertwining, f'.isIntertwining, hΦ]
  have hc' (w : W) (w' : W') : Φ (f w) (f' w') = c * β w w' := by
    simpa using LinearMap.congr_fun₂ hc w w'
  obtain rfl | h0 := eq_or_ne β 0
  · simp [hc']
  · obtain ⟨p, q, hpq, hh⟩ := exists_forall_multiplicityPairing_apply (ρ := ρ) (ρ' := ρ') (Φ := Φ)
      (σ := σ) (σ' := σ') (exists_apply_apply_eq_one_iff.2 h0)
    rw [hh, hc', hc', hpq, mul_one]

/-- **The factorization characterizes the pairing of multiplicity spaces**: under the hypotheses of
`Representation.multiplicityPairing_mul_apply`, a pairing `h` of `Hom_G(σ, ρ)` with `Hom_G(σ', ρ')`
is the one induced by `Φ` and `β` exactly when `h f f' * β w w' = Φ (f w) (f' w')`. -/
theorem eq_multiplicityPairing_iff (hΦ : ∀ g v v', Φ (ρ g v) (ρ' (τ g) v') = Φ v v')
    (hσ' : σ'.IsAbsolutelyIrreducible) (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w')
    (hnd : β.Nondegenerate) {h : IntertwiningMap σ ρ →ₗ[k] IntertwiningMap σ' ρ' →ₗ[k] k} :
    h = multiplicityPairing ρ ρ' σ σ' Φ β ↔
      ∀ f f' w w', h f f' * β w w' = Φ (f w) (f' w') := by
  have hfac := multiplicityPairing_mul_apply hΦ hσ' hβ hnd
  refine ⟨fun hh ↦ hh ▸ hfac, fun hh ↦ LinearMap.ext₂ fun f f' ↦ ?_⟩
  have := hσ'.finiteDimensional
  have := (hσ'.isIrreducible.of_nondegenerate hβ hnd).nontrivial
  obtain ⟨p, hp⟩ := exists_apply_apply_eq_one_iff.2 hnd.1.ne_zero
  simpa [hp] using (hh f f' p.fst p.snd).trans (hfac f f' p.fst p.snd).symm

/-- **The symmetry of the pairing of multiplicity spaces.** Let `Φ` be a `τ`-invariant form on
`ρ` with `Φ v u = b * Φ u (ρ t v)`, and `β` a nondegenerate `τ`-invariant pairing between `σ` and
the absolutely irreducible `σ'`. If `β'` is a pairing in the other order with
`b * β w (σ' t w') = ε * β' w' w`, then the pairings of multiplicity spaces satisfy
`h' f' f = ε * h f f'`. For `σ = σ'` and `β = β'` the form on `Hom_G(σ, ρ)` is therefore symmetric
if the signs of `Φ` and `β` agree, that is for `ε = 1`. If they are opposite, that is for `ε = -1`,
it is skew-symmetric, and so alternating in characteristic different from two. -/
theorem multiplicityPairing_comm_of_sign {Φ : LinearMap.BilinForm k V}
    {β' : W' →ₗ[k] W →ₗ[k] k} (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v')
    {b : k} {t : G} (hs : ∀ u v, Φ v u = b * Φ u (ρ t v)) (hσ' : σ'.IsAbsolutelyIrreducible)
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w') (hnd : β.Nondegenerate)
    {ε : k} (hε : ∀ w w', b * β w (σ' t w') = ε * β' w' w)
    (f : IntertwiningMap σ ρ) (f' : IntertwiningMap σ' ρ) :
    multiplicityPairing ρ ρ σ' σ Φ β' f' f = ε * multiplicityPairing ρ ρ σ σ' Φ β f f' := by
  have hfac := multiplicityPairing_mul_apply hΦ hσ' hβ hnd f f'
  obtain rfl | h0 := eq_or_ne β' 0
  · -- Then `b = 0`, and hence `Φ = 0`.
    have := hσ'.isIrreducible.nontrivial
    obtain ⟨p, hp⟩ := exists_apply_apply_eq_one_iff.2 <|
      (LinearMap.flip_separatingLeft.2 hnd.2).ne_zero
    obtain ⟨w', hw'⟩ := (σ'.apply_bijective t).surjective p.fst
    have hw : β p.snd (σ' t w') = 1 := by rwa [hw']
    have hb : b = 0 := by simpa [hw] using hε p.snd w'
    have h : multiplicityPairing ρ ρ σ σ' Φ β f f' = 0 := by
      simpa [hw, hs (f' _), hb] using hfac p.snd (σ' t w')
    simp [h]
  · obtain ⟨w', w, hw, hh⟩ := exists_forall_multiplicityPairing_apply (ρ := ρ) (ρ' := ρ) (Φ := Φ)
      (σ := σ') (σ' := σ) (exists_apply_apply_eq_one_iff.2 h0)
    rw [hh, hs, ← f'.isIntertwining, ← hfac]
    linear_combination multiplicityPairing ρ ρ σ σ' Φ β f f' * (hε w w' + ε * hw)

/-- The case of `Representation.multiplicityPairing_isSymm_or_isAlt` in which `β` is nondegenerate
and `τ`-invariant. -/
private theorem multiplicityPairing_isSymm_or_isAlt_of_nondegenerate {Φ : LinearMap.BilinForm k V}
    {β : LinearMap.BilinForm k W} (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v')
    {b : k} {t : G} (hs : ∀ u v, Φ v u = b * Φ u (ρ t v)) (hσ : σ.IsAbsolutelyIrreducible)
    (hβ : ∀ g w w', β (σ g w) (σ (τ g) w') = β w w') (hnd : β.Nondegenerate) :
    LinearMap.BilinForm.IsSymm (multiplicityPairing ρ ρ σ σ Φ β) ∨
      LinearMap.BilinForm.IsAlt (multiplicityPairing ρ ρ σ σ Φ β) := by
  have := hσ.isIrreducible.nontrivial
  obtain ⟨⟨w', w⟩, hw⟩ := exists_apply_apply_eq_one_iff.2 hnd.1.ne_zero
  set h := multiplicityPairing ρ ρ σ σ Φ β with hh
  have hfac := multiplicityPairing_mul_apply hΦ hσ hβ hnd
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
    (σ := σ) (σ' := σ) (exists_apply_apply_eq_one_iff.2 h)
  by_cases h0 : ∀ (f f' : IntertwiningMap σ ρ) w w', Φ (f w) (f' w') = 0
  · exact .inl ⟨fun f f' ↦ by simp [hh, h0]⟩
  push Not at h0
  obtain ⟨f₀, f₀', w, w', h0⟩ := h0
  -- The restriction `γ` of `Φ` along `f₀` and `f₀'` is a nondegenerate invariant pairing.
  let γ : LinearMap.BilinForm k W := Φ.compl₁₂ f₀.toLinearMap f₀'.toLinearMap
  have hγ (g w w') : γ (σ g w) (σ (τ g) w') = γ w w' := by
    simp [γ, f₀.isIntertwining, f₀'.isIntertwining, hΦ]
  have hγn : γ.Nondegenerate := hσ.isIrreducible.nondegenerate_of_ne_zero hσ.isIrreducible hγ
    fun h ↦ h0 (LinearMap.congr_fun₂ h w w')
  have hfac (f f') : multiplicityPairing ρ ρ σ σ Φ β f f' =
      multiplicityPairing ρ ρ σ σ Φ γ f f' * γ p q :=
    (hh f f').trans (multiplicityPairing_mul_apply hΦ hσ hγ hγn f f' p q).symm
  refine (multiplicityPairing_isSymm_or_isAlt_of_nondegenerate hΦ hs hσ hγ hγn).imp
    (fun H ↦ ⟨fun f f' ↦ ?_⟩) fun H f ↦ ?_
  · simpa [hfac] using .inl (H.eq f f')
  · rw [hfac, H.self_eq_zero, zero_mul]

/-- **The form on the multiplicity space of a constituent of the same sign is symmetric**: `Φ` has
sign `b` and the self-pairing `β` of `σ` satisfies the same sign condition as `Φ`. -/
theorem multiplicityPairing_isSymm_of_sign {Φ : LinearMap.BilinForm k V}
    {β : LinearMap.BilinForm k W} (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v')
    {b : k} {t : G} (hs : ∀ u v, Φ v u = b * Φ u (ρ t v)) (hσ : σ.IsAbsolutelyIrreducible)
    (hβ : ∀ g w w', β (σ g w) (σ (τ g) w') = β w w')
    (hε : ∀ w w', β w' w = b * β w (σ t w')) :
    LinearMap.BilinForm.IsSymm (multiplicityPairing ρ ρ σ σ Φ β) := by
  obtain rfl | h0 := eq_or_ne β 0
  · exact ⟨fun f f' ↦ by simp⟩
  have hnd := hσ.isIrreducible.nondegenerate_of_ne_zero hσ.isIrreducible hβ h0
  exact ⟨fun f f' ↦ by
    simpa using multiplicityPairing_comm_of_sign hΦ hs hσ hβ hnd (β' := β) (ε := 1)
      (fun w w' ↦ by rw [one_mul, hε w w']) f' f⟩

/-- **The form on the multiplicity space of a constituent of the opposite sign is alternating**,
in characteristic different from two: `Φ` has sign `b` and the self-pairing `β` of `σ` satisfies
the sign condition for `-b`. -/
theorem multiplicityPairing_isAlt_of_sign [NeZero (2 : k)] {Φ : LinearMap.BilinForm k V}
    {β : LinearMap.BilinForm k W} (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v')
    {b : k} {t : G} (hs : ∀ u v, Φ v u = b * Φ u (ρ t v)) (hσ : σ.IsAbsolutelyIrreducible)
    (hβ : ∀ g w w', β (σ g w) (σ (τ g) w') = β w w')
    (hε : ∀ w w', β w' w = -b * β w (σ t w')) :
    LinearMap.BilinForm.IsAlt (multiplicityPairing ρ ρ σ σ Φ β) := fun f ↦ by
  obtain rfl | h0 := eq_or_ne β 0
  · simp
  have hnd := hσ.isIrreducible.nondegenerate_of_ne_zero hσ.isIrreducible hβ h0
  have h := multiplicityPairing_comm_of_sign hΦ hs hσ hβ hnd (β' := β) (ε := -1)
    (fun w w' ↦ by rw [hε w w']; ring) f f
  exact (mul_eq_zero.1 (by linear_combination h :
    (2 : k) * multiplicityPairing ρ ρ σ σ Φ β f f = 0)).resolve_left two_ne_zero

/-- If a semisimple `ρ'` is paired with `ρ` by a left-separating `τ`-invariant `Φ`, and `β` is a
nondegenerate `τ`-invariant pairing of `σ` with the irreducible `σ'`, then every nonzero map
`f : σ → ρ` has a partner `f' : σ' → ρ'` through which `Φ` restricts to `β`. -/
private theorem exists_forall_apply_apply_eq_of_ne_zero [ρ'.IsSemisimpleRepresentation]
    [FiniteDimensional k W'] (hΦ : ∀ g v v', Φ (ρ g v) (ρ' (τ g) v') = Φ v v')
    (hΦl : Φ.SeparatingLeft) (hσ' : σ'.IsIrreducible)
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w') (hnd : β.Nondegenerate)
    {f : IntertwiningMap σ ρ} (hf : f ≠ 0) :
    ∃ f' : IntertwiningMap σ' ρ', ∀ w w', Φ (f w) (f' w') = β w w' := by
  -- The adjoint `T : ρ' → σ'` of `f` is nonzero, so it is onto and has a section.
  obtain ⟨T, hT⟩ := exists_intertwiningMap_of_nondegenerate (σ'' := ρ')
    (γ := Φ ∘ₗ f.toLinearMap) hβ hnd fun g w v' ↦ by simp [f.isIntertwining, hΦ]
  have hT0 : T ≠ 0 := by
    rintro rfl
    exact hf <| IntertwiningMap.ext <| LinearMap.ext fun w ↦ hΦl _ fun v' ↦ by simpa using hT w v'
  obtain ⟨f', hf'⟩ := T.exists_comp_eq_id_of_surjective
    ((IsIrreducible.surjective_or_eq_zero T).resolve_right hT0)
  refine ⟨f', fun w w' ↦ (hT w _).trans ?_⟩
  rw [← IntertwiningMap.comp_apply, hf', IntertwiningMap.id_apply]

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
  have hσ := hσ'.of_nondegenerate hβ hnd
  have := hσ.nontrivial
  obtain ⟨p, q, hpq, hh⟩ := exists_forall_multiplicityPairing_apply (ρ := ρ) (ρ' := ρ') (Φ := Φ)
    (σ := σ) (σ' := σ') (exists_apply_apply_eq_one_iff.2 hnd.1.ne_zero)
  constructor
  · refine fun f hf ↦ by_contra fun hf0 ↦ ?_
    obtain ⟨f', hf'⟩ := exists_forall_apply_apply_eq_of_ne_zero hΦ hΦnd.1 hσ' hβ hnd hf0
    exact one_ne_zero (hpq.symm.trans ((hf' p q).symm.trans ((hh f f').symm.trans (hf f'))))
  · refine fun f' hf' ↦ by_contra fun hf0 ↦ ?_
    obtain ⟨f, hf⟩ := exists_forall_apply_apply_eq_of_ne_zero (flip_apply_symm_apply hΦ)
      (LinearMap.flip_separatingLeft.2 hΦnd.2) hσ (flip_apply_symm_apply hβ)
      (LinearMap.flip_nondegenerate.2 hnd) hf0
    exact one_ne_zero (hpq.symm.trans ((hf q p).symm.trans ((hh f f').symm.trans (hf' f))))

end MultiplicityPairing

end Representation
