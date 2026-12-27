/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.RepresentationTheory.Isotypic.Commutant
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# The pairing of multiplicity spaces induced by an invariant pairing

Let `τ` be an automorphism of a group `G`. A pairing `β` between the spaces of two representations
`σ` and `σ'` of `G` is *`τ`-invariant* if `β (σ g w) (σ' (τ g) w') = β w w'` for all `g`. For
`τ = 1` these are the invariant pairings; for a subgroup `G` of index two in a larger group and
`τ` the conjugation by an element outside `G`, they are the pairings that make representations of
`G` conjugate-dual to each other.

By Schur's lemma, a `τ`-invariant pairing of irreducible representations is zero or nondegenerate,
and an absolutely irreducible `σ` has at most one `τ`-invariant pairing with a given irreducible
representation, up to scalars. Consequently a `τ`-invariant pairing `Φ` between `ρ` and `ρ'`
factors on isotypic components: if `β` is a nondegenerate `τ`-invariant pairing between `σ` and
`σ'`, there is a pairing `h` of the multiplicity spaces `Hom_G(σ, ρ)` and `Hom_G(σ', ρ')` with

`Φ (f w) (f' w') = h f f' * β w w'`.

This is `Representation.multiplicityPairing`. It is nondegenerate when `Φ` is
(`Representation.multiplicityPairing_nondegenerate`). When `Φ` is a form on a single
representation satisfying the sign condition `Φ v u = b * Φ u (ρ t v)`, for a scalar `b` and an
element `t` of `G`, the form on the multiplicity space of a self-paired `σ` is symmetric or
alternating (`Representation.multiplicityPairing_isSymm_or_isAlt`). For `t = 1` and `b = ±1` this
sign condition says that `Φ` is symmetric or alternating.

## Main definitions

* `Representation.multiplicityPairing`: the pairing of multiplicity spaces.

## Main results

* `Representation.exists_intertwiningMap_of_nondegenerate`: a `τ`-invariant pairing factors
  through a nondegenerate one by an equivariant map.
* `Representation.eq_zero_of_nondegenerate_of_isEmpty_equiv`: an irreducible representation is
  paired nontrivially with at most one irreducible representation.
* `Representation.IsIrreducible.nondegenerate_of_ne_zero`: a nonzero `τ`-invariant pairing of
  irreducible representations is nondegenerate.
* `Representation.multiplicityPairing_mul_apply`: the factorization of `Φ` on isotypic components.
* `Representation.multiplicityPairing_comm_of_sign`: the symmetry of the pairing of multiplicity
  spaces, from the signs of `Φ` and of the pairing of irreducible representations. In particular
  the form on the multiplicity space of a self-paired `σ` is symmetric if the two signs agree and
  alternating if they are opposite (`Representation.multiplicityPairing_isSymm_of_sign`,
  `Representation.multiplicityPairing_isAlt_of_sign`).

## References

* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012), §§3 and 4.
-/

public section

open Module

namespace Representation

variable {k G V V' W W' W'' : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup V'] [Module k V'] [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
  [AddCommGroup W''] [Module k W''] {τ : G ≃* G}

/-! ### Schur's lemma for twisted invariant pairings -/

section Schur

variable {σ : Representation k G W} {σ' : Representation k G W'} {σ'' : Representation k G W''}
  {β : W →ₗ[k] W' →ₗ[k] k} {γ : W →ₗ[k] W'' →ₗ[k] k}

/-- The transpose of a `τ`-invariant pairing is `τ⁻¹`-invariant. -/
private theorem flip_apply_symm_apply (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w') (g : G)
    (w' : W') (w : W) : β.flip (σ' g w') (σ (τ.symm g) w) = β.flip w' w := by
  simpa using hβ (τ.symm g) w w'

/-- **A `τ`-invariant pairing factors through a nondegenerate one**: if `β` is a nondegenerate
`τ`-invariant pairing between `σ` and the finite-dimensional `σ'`, then every `τ`-invariant
pairing between `σ` and `σ''` is `(w, w'') ↦ β w (T w'')` for an equivariant map `T : σ'' → σ'`. -/
theorem exists_intertwiningMap_of_nondegenerate [FiniteDimensional k W']
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w') (hnd : β.Nondegenerate)
    (hγ : ∀ g w w'', γ (σ g w) (σ'' (τ g) w'') = γ w w'') :
    ∃ T : IntertwiningMap σ'' σ', ∀ w w'', γ w w'' = β w (T w'') := by
  have : β.IsPerfPair := .of_injective'
    (LinearMap.ker_eq_bot.1 (LinearMap.separatingLeft_iff_ker_eq_bot.1 hnd.1))
    (LinearMap.ker_eq_bot.1 (LinearMap.separatingRight_iff_flip_ker_eq_bot.1 hnd.2))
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
  let K : Subrepresentation σ := ⟨LinearMap.ker β, fun g w hw ↦ LinearMap.ext fun w' ↦ by
    obtain ⟨w', rfl⟩ := (σ'.apply_bijective (τ g)).surjective w'
    rw [hβ, LinearMap.mem_ker.1 hw]
    rfl⟩
  refine LinearMap.separatingLeft_iff_ker_eq_bot.2 <|
    ((hσ.eq_bot_or_eq_top K).imp (congrArg Subrepresentation.toSubmodule) fun h ↦ ?_).resolve_right
      (fun h : LinearMap.ker β = ⊤ ↦ h0 (LinearMap.ker_eq_top.1 h))
  exact congrArg Subrepresentation.toSubmodule h

/-- **A nonzero `τ`-invariant pairing of irreducible representations is nondegenerate.** -/
theorem IsIrreducible.nondegenerate_of_ne_zero (hσ : σ.IsIrreducible) (hσ' : σ'.IsIrreducible)
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w') (h0 : β ≠ 0) : β.Nondegenerate :=
  ⟨hσ.separatingLeft_of_ne_zero hβ h0, LinearMap.flip_separatingLeft.1 <|
    hσ'.separatingLeft_of_ne_zero (flip_apply_symm_apply hβ) fun h ↦ h0 <| by
      rw [← LinearMap.flip_flip β, h]; rfl⟩

end Schur

/-! ### The pairing of multiplicity spaces -/

section MultiplicityPairing

open Classical in
/-- **The pairing of multiplicity spaces** `Hom_G(σ, ρ)` and `Hom_G(σ', ρ')` induced by a pairing
`Φ` between the spaces of `ρ` and `ρ'` and a nonzero pairing `β` between those of `σ` and `σ'`: the
value `Φ (f w) (f' w')` at vectors with `β w w' = 1`. When `Φ` and `β` are invariant it satisfies
`Φ (f w) (f' w') = multiplicityPairing ρ ρ' σ σ' Φ β f f' * β w w'` for all `w` and `w'`
(`Representation.multiplicityPairing_mul_apply`), and in particular does not depend on the choice
of these vectors. -/
noncomputable def multiplicityPairing (ρ : Representation k G V) (ρ' : Representation k G V')
    (σ : Representation k G W) (σ' : Representation k G W') (Φ : V →ₗ[k] V' →ₗ[k] k)
    (β : W →ₗ[k] W' →ₗ[k] k) : IntertwiningMap σ ρ →ₗ[k] IntertwiningMap σ' ρ' →ₗ[k] k :=
  if h : ∃ p : W × W', β p.fst p.snd = 1 then
    Φ.compl₁₂ ((IntertwiningMap.toLinearMapl σ ρ).flip h.choose.fst)
      ((IntertwiningMap.toLinearMapl σ' ρ').flip h.choose.snd)
  else 0

variable {ρ : Representation k G V} {ρ' : Representation k G V'} {σ : Representation k G W}
  {σ' : Representation k G W'} {Φ : V →ₗ[k] V' →ₗ[k] k} {β : W →ₗ[k] W' →ₗ[k] k}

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
  by_cases h : ∃ p : W × W', β p.fst p.snd = 1
  · rw [hc', multiplicityPairing, dite_eq_left h]
    simp [hc', h.choose_spec]
  · have h0 : β w w' = 0 := by
      by_contra h0
      exact h ⟨((β w w')⁻¹ • w, w'), by simp [h0]⟩
    simp [hc', h0]

/-- **Isometries preserve the pairings of multiplicity spaces**: if endomorphisms `T` of `ρ` and
`T'` of `ρ'` satisfy `Φ (T v) (T' v') = Φ v v'`, their actions by composition preserve the pairing
between `Hom_G(σ, ρ)` and `Hom_G(σ', ρ')`. -/
theorem multiplicityPairing_comp_comp (hΦ : ∀ g v v', Φ (ρ g v) (ρ' (τ g) v') = Φ v v')
    [Nontrivial W] (hσ' : σ'.IsAbsolutelyIrreducible)
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w') (hnd : β.Nondegenerate)
    {T : IntertwiningMap ρ ρ} {T' : IntertwiningMap ρ' ρ'} (hT : ∀ v v', Φ (T v) (T' v') = Φ v v')
    (f : IntertwiningMap σ ρ) (f' : IntertwiningMap σ' ρ') :
    multiplicityPairing ρ ρ' σ σ' Φ β (T.comp f) (T'.comp f') =
      multiplicityPairing ρ ρ' σ σ' Φ β f f' := by
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hnd.1.ne_zero
  obtain ⟨w', hw'⟩ := DFunLike.ne_iff.1 hw
  have hfac := multiplicityPairing_mul_apply hΦ hσ' hβ hnd
  exact mul_right_cancel₀ hw' ((hfac _ _ w w').trans ((hT _ _).trans (hfac f f' w w').symm))

/-- **The symmetry of the pairing of multiplicity spaces.** Let `Φ` be a `τ`-invariant form on
`ρ` with `Φ v u = b * Φ u (ρ t v)`. If `β` and `β'` are pairings between `σ` and `σ'` in the two
orders, with `b * β w (σ' t w') = ε * β' w' w`, then the pairings of multiplicity spaces satisfy
`h' f' f = ε * h f f'`. For `σ = σ'` and `β = β'` the form on `Hom_G(σ, ρ)` is therefore symmetric
if the signs of `Φ` and `β` agree and alternating if they are opposite. -/
theorem multiplicityPairing_comm_of_sign {Φ : LinearMap.BilinForm k V}
    {β' : W' →ₗ[k] W →ₗ[k] k} (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v')
    {b : k} {t : G} (hs : ∀ u v, Φ v u = b * Φ u (ρ t v))
    (hσ : σ.IsAbsolutelyIrreducible) (hσ' : σ'.IsAbsolutelyIrreducible)
    (hβ : ∀ g w w', β (σ g w) (σ' (τ g) w') = β w w') (hnd : β.Nondegenerate)
    (hβ' : ∀ g w' w, β' (σ' g w') (σ (τ g) w) = β' w' w) (hnd' : β'.Nondegenerate)
    {ε : k} (hε : ∀ w w', b * β w (σ' t w') = ε * β' w' w)
    (f : IntertwiningMap σ ρ) (f' : IntertwiningMap σ' ρ) :
    multiplicityPairing ρ ρ σ' σ Φ β' f' f = ε * multiplicityPairing ρ ρ σ σ' Φ β f f' := by
  have := hσ'.isIrreducible.nontrivial
  obtain ⟨w', hw'⟩ := DFunLike.ne_iff.1 hnd'.1.ne_zero
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hw'
  refine mul_right_cancel₀ (b := β' w' w) hw ?_
  rw [multiplicityPairing_mul_apply hΦ hσ hβ' hnd', hs, ← f'.isIntertwining,
    ← multiplicityPairing_mul_apply hΦ hσ' hβ hnd, mul_left_comm, hε, mul_left_comm, mul_assoc]

/-- **The form on the multiplicity space of a self-paired representation is symmetric or
alternating**, for a `τ`-invariant form `Φ` on `ρ` with `Φ v u = b * Φ u (ρ t v)`, over a field of
any characteristic. -/
theorem multiplicityPairing_isSymm_or_isAlt {Φ : LinearMap.BilinForm k V}
    {β : LinearMap.BilinForm k W} (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v')
    {b : k} {t : G} (hs : ∀ u v, Φ v u = b * Φ u (ρ t v)) (hσ : σ.IsAbsolutelyIrreducible)
    (hβ : ∀ g w w', β (σ g w) (σ (τ g) w') = β w w') (hnd : β.Nondegenerate) :
    LinearMap.BilinForm.IsSymm (multiplicityPairing ρ ρ σ σ Φ β) ∨
      LinearMap.BilinForm.IsAlt (multiplicityPairing ρ ρ σ σ Φ β) := by
  have := hσ.isIrreducible.nontrivial
  obtain ⟨w', w, hw⟩ := LinearMap.BilinForm.exists_apply_eq_one_of_ne_zero hnd.1.ne_zero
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

/-- **The form on the multiplicity space of a constituent of the same sign is symmetric**: `Φ` has
sign `b` and the self-pairing `β` of `σ` satisfies the same sign condition as `Φ`. -/
theorem multiplicityPairing_isSymm_of_sign {Φ : LinearMap.BilinForm k V}
    {β : LinearMap.BilinForm k W} (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v')
    {b : k} {t : G} (hs : ∀ u v, Φ v u = b * Φ u (ρ t v)) (hσ : σ.IsAbsolutelyIrreducible)
    (hβ : ∀ g w w', β (σ g w) (σ (τ g) w') = β w w') (hnd : β.Nondegenerate)
    (hε : ∀ w w', β w' w = b * β w (σ t w')) :
    LinearMap.BilinForm.IsSymm (multiplicityPairing ρ ρ σ σ Φ β) :=
  ⟨fun f f' ↦ by
    simpa using multiplicityPairing_comm_of_sign hΦ hs hσ hσ hβ hnd hβ hnd (ε := 1)
      (fun w w' ↦ by rw [one_mul, hε w w']) f' f⟩

/-- **The form on the multiplicity space of a constituent of the opposite sign is alternating**,
in characteristic different from two: `Φ` has sign `b` and the self-pairing `β` of `σ` satisfies
the sign condition for `-b`. -/
theorem multiplicityPairing_isAlt_of_sign [NeZero (2 : k)] {Φ : LinearMap.BilinForm k V}
    {β : LinearMap.BilinForm k W} (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v')
    {b : k} {t : G} (hs : ∀ u v, Φ v u = b * Φ u (ρ t v)) (hσ : σ.IsAbsolutelyIrreducible)
    (hβ : ∀ g w w', β (σ g w) (σ (τ g) w') = β w w') (hnd : β.Nondegenerate)
    (hε : ∀ w w', β w' w = -b * β w (σ t w')) :
    LinearMap.BilinForm.IsAlt (multiplicityPairing ρ ρ σ σ Φ β) := fun f ↦ by
  have h := multiplicityPairing_comm_of_sign hΦ hs hσ hσ hβ hnd hβ hnd (ε := -1)
    (fun w w' ↦ by rw [hε w w']; ring) f f
  exact (mul_eq_zero.1 (by linear_combination h :
    (2 : k) * multiplicityPairing ρ ρ σ σ Φ β f f = 0)).resolve_left two_ne_zero

end MultiplicityPairing

/-! ### Nondegeneracy -/

section Nondegenerate

variable {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {ρ : Representation k G V} {σ : ∀ i, Representation k G (W i)}
  {Φ : LinearMap.BilinForm k V}

/-- **Isotypic components that are not paired are orthogonal**: let `β` be a nondegenerate
`τ`-invariant pairing between `σ i` and `σ j`. For a `τ`-invariant form on `ρ`, the images of the
maps `σ i → ρ` are orthogonal to those of the maps `σ l → ρ` for every `l ≠ j`. -/
theorem apply_apply_eq_zero_of_ne_right (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v')
    (hσ : ∀ i, (σ i).IsAbsolutelyIrreducible)
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j) {i j l : ι}
    {β : W i →ₗ[k] W j →ₗ[k] k} (hβ : ∀ g w w', β (σ i g w) (σ j (τ g) w') = β w w')
    (hnd : β.Nondegenerate) (hl : l ≠ j) (f : IntertwiningMap (σ i) ρ)
    (f' : IntertwiningMap (σ l) ρ) (w : W i) (w' : W l) : Φ (f w) (f' w') = 0 := by
  have := (hσ j).finiteDimensional
  have := (hσ j).isIrreducible
  have := (hσ l).isIrreducible
  have : IsEmpty ((σ l).Equiv (σ j)) := not_nonempty_iff.1 fun h ↦ hl (hσσ l j h)
  exact LinearMap.congr_fun₂ (eq_zero_of_nondegenerate_of_isEmpty_equiv hβ hnd
    (σ'' := σ l) (γ := Φ.compl₁₂ f.toLinearMap f'.toLinearMap) fun g w w' ↦ by
      simp [f.isIntertwining, f'.isIntertwining, hΦ]) w w'

/-- The counterpart of `Representation.apply_apply_eq_zero_of_ne_right` in the other argument: the
images of the maps `σ l → ρ`, for `l ≠ i`, are orthogonal to those of the maps `σ j → ρ`. -/
theorem apply_apply_eq_zero_of_ne_left (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v')
    (hσ : ∀ i, (σ i).IsAbsolutelyIrreducible)
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j) {i j l : ι}
    {β : W i →ₗ[k] W j →ₗ[k] k} (hβ : ∀ g w w', β (σ i g w) (σ j (τ g) w') = β w w')
    (hnd : β.Nondegenerate) (hl : l ≠ i) (f : IntertwiningMap (σ l) ρ)
    (f' : IntertwiningMap (σ j) ρ) (w : W l) (w' : W j) : Φ (f w) (f' w') = 0 :=
  apply_apply_eq_zero_of_ne_right (Φ := LinearMap.flip Φ) (flip_apply_symm_apply hΦ) hσ hσσ
    (flip_apply_symm_apply hβ) (LinearMap.flip_nondegenerate.2 hnd) hl f' f w' w

/-- **The pairing of multiplicity spaces is nondegenerate.** Let `σ i` be pairwise inequivalent
absolutely irreducible representations such that every irreducible subrepresentation of the
semisimple representation `ρ` is equivalent to some `σ i`, and let `Φ` be a nondegenerate
`τ`-invariant form on `ρ`. A nondegenerate `τ`-invariant pairing between `σ i` and `σ j` then
induces a nondegenerate pairing between `Hom_G(σ i, ρ)` and `Hom_G(σ j, ρ)`. -/
theorem multiplicityPairing_nondegenerate [ρ.IsSemisimpleRepresentation]
    (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v')
    (hΦnd : Φ.Nondegenerate) (hσ : ∀ i, (σ i).IsAbsolutelyIrreducible)
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i))) {i j : ι}
    {β : W i →ₗ[k] W j →ₗ[k] k} (hβ : ∀ g w w', β (σ i g w) (σ j (τ g) w') = β w w')
    (hnd : β.Nondegenerate) :
    (multiplicityPairing ρ ρ (σ i) (σ j) Φ β).Nondegenerate := by
  constructor
  · refine fun f hf ↦ IntertwiningMap.ext (LinearMap.ext fun w ↦ hΦnd.1 _ fun v ↦ ?_)
    refine LinearMap.congr_fun (linearMap_ext_of_forall_apply hρ (S := Φ (f w)) (T := 0)
      fun l f' w' ↦ ?_) v
    obtain rfl | hl := eq_or_ne l j
    · simpa [hf f'] using (multiplicityPairing_mul_apply hΦ (hσ l) hβ hnd f f' w w').symm
    · simpa using apply_apply_eq_zero_of_ne_right hΦ hσ hσσ hβ hnd hl f f' w w'
  · refine fun f' hf' ↦ IntertwiningMap.ext (LinearMap.ext fun w' ↦ hΦnd.2 _ fun v ↦ ?_)
    refine LinearMap.congr_fun (linearMap_ext_of_forall_apply hρ
      (S := LinearMap.flip Φ (f' w')) (T := 0) fun l f w ↦ ?_) v
    obtain rfl | hl := eq_or_ne l i
    · simpa [hf' f] using (multiplicityPairing_mul_apply hΦ (hσ j) hβ hnd f f' w w').symm
    · simpa using apply_apply_eq_zero_of_ne_left hΦ hσ hσσ hβ hnd hl f f' w w'

end Nondegenerate

end Representation
