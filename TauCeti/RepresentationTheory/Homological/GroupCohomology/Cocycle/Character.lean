/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.TieIdeal
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Ribet

import Mathlib.Algebra.GroupWithZero.Action.Regular
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

/-!
# Character cocycles

Let `O` be a commutative ring, `G` a type with a multiplication (a group in applications),
`χ : G → O` a map (a character in applications), `w : G → M` a map to an `O`-module, `T ⊆ G` and
`γ, a ∈ G`. A **character cocycle** with values in an `O`-module `V`
(`TauCeti.IsCharacterCocycle w χ T γ a c`) is a Ribet cocycle `c ∈ TauCeti.ribetCocycles O V w χ T`,
that is a `χ`-cocycle `c : G → V` vanishing on `T` and obeying every scalar relation of `w`, such
that, if `c γ = 0`, then `(χ g - 1) • c a = 0` for every `g ∈ G`. The condition at `γ` is not
stable under addition, so the character cocycles do not form a submodule: Ribet's method asks
instead that every member of a chosen module of functions be a character cocycle, and that this
module be detected by a finite set (`Submodule.IsDetectedBy`).

Such modules arise as modules of functions (`Submodule.functionModule`) of modules of relations.
If a module of relations `N` along `Φ` and `z` contains the cocycle rows
`z (g h) - z g - χ g • z h`, the rows `z t` for `t ∈ T`, the rows `∑_g θ_g • z g` of the scalar
relations `∑_g θ_g • w g = 0`, and the rows `(χ g - 1) • (c₁ • z γ + z a)`, then every function of
`N` with values in `O ⧸ (p)` is a character cocycle
(`TauCeti.isCharacterCocycle_of_mem_functionModule`). In Ribet's method these relations are the
rows tied modulo a left ideal of a group algebra `R[G]`, read through an algebra map `f` that sends
each `g` to the scalar `χ g`: the cocycle rows, the generator rows and the rows of the scalar
relations are tied, and the last rows are the images, for `χ γ = 1`, of the multiples by `g - 1`
of the row of the tied normalizer `n + (1 - n)(a - 1)`, `n = c₁ (γ - 1)`
(`AlgHom.map_sub_one_mul_tiedNormalizerRow_of_map_single_eq_one`). So the functions of the tied
rows read on `χ` are character cocycles
(`TauCeti.isCharacterCocycle_of_mem_functionModule_tiedRows`).

In Ribet's method `w g = (u_x(g) - 1)_x` for a finite family of representations `u_x`, the
coefficients are `V = O ⧸ (p)`, and `T` is a finite set of elements `δ_v` at which the character is
trivial.

## Main definitions

* `TauCeti.IsCharacterCocycle w χ T γ a c`: `c` is a Ribet cocycle for `χ` relative to `w`
  vanishing on `T`, and `c γ = 0` implies `(χ g - 1) • c a = 0` for every `g`.

## Main results

* `TauCeti.isCharacterCocycle_iff`: the defining conditions.
* `TauCeti.IsCharacterCocycle.anti`: fewer vanishing conditions keep a character cocycle.
* `TauCeti.isCharacterCocycle_comp_iff`: an injective map of coefficients preserves and reflects
  character cocycles.
* `TauCeti.IsCharacterCocycle.apply_eq_zero_of_isSMulRegular`: if `c γ = 0` and some `χ g - 1`
  acts injectively on `V`, then `c a = 0`.
* `TauCeti.isCharacterCocycle_of_mem_functionModule`: the functions of a module of relations
  containing the cocycle rows, the rows at `T`, the rows of the scalar relations of `w` and the
  rows `(χ g - 1) • (c₁ • z γ + z a)` are character cocycles.
* `TauCeti.isCharacterCocycle_of_mem_functionModule_tiedRows`: the functions of a module
  containing the rows tied modulo a left ideal of `R[G]`, read through an algebra map that sends
  each `g` to `χ g` with `χ γ = 1`, are character cocycles, when the ideal contains the scalar
  relations of `w` and the multiples `(g - 1) ρ₀` of the tied normalizer `ρ₀`.

## Provenance

The definition follows `New.Selmer.IsCharacterCocycle`,
`TauCeti.isCharacterCocycle_of_mem_functionModule` follows
`New.Selmer.isCharacterCocycle_of_mem_formsMod` (file
`src/New/Congruences/FirstOrder/FittingBlock.lean`), and
`TauCeti.isCharacterCocycle_of_mem_functionModule_tiedRows` follows
`New.Selmer.isCharacterCocycle_of_tiedRows` (file
`src/New/Congruences/FirstOrder/RibetMatrices.lean`), in grh-lean
(https://github.com/lsernau/grh-lean, at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). Here the values of a character cocycle lie in any
`O`-module, `χ` is any map, the vanishing points form any set, and the Ribet relations are those
of any map `w`; the tied rows are taken modulo any left ideal of `R[G]` containing the needed
relations, over any `O`-algebra `R`, and are read through any algebra map and linear map.
-/

public section

namespace TauCeti

section Basic

variable {G O M V : Type*} [Mul G] [CommRing O] [AddCommMonoid M] [Module O M]
  [AddCommMonoid V] [Module O V]

/-- A **character cocycle** relative to `w : G → M`, for `χ : G → O`, vanishing on `T`, at
`γ, a ∈ G`: a Ribet cocycle `c ∈ TauCeti.ribetCocycles O V w χ T` such that, if `c γ = 0`, then
`(χ g - 1) • c a = 0` for every `g ∈ G`. -/
def IsCharacterCocycle (w : G → M) (χ : G → O) (T : Set G) (γ a : G) (c : G → V) : Prop :=
  c ∈ ribetCocycles O V w χ T ∧ (c γ = 0 → ∀ g, (χ g - 1) • c a = 0)

variable {w : G → M} {χ : G → O} {T : Set G} {γ a : G} {c : G → V}

/-- The defining conditions of a character cocycle. -/
@[simp]
theorem isCharacterCocycle_iff :
    IsCharacterCocycle w χ T γ a c ↔
      c ∈ ribetCocycles O V w χ T ∧ (c γ = 0 → ∀ g, (χ g - 1) • c a = 0) :=
  Iff.rfl

/-- A character cocycle is a Ribet cocycle. -/
theorem IsCharacterCocycle.mem_ribetCocycles (hc : IsCharacterCocycle w χ T γ a c) :
    c ∈ ribetCocycles O V w χ T :=
  hc.1

/-- If a character cocycle vanishes at `γ`, every `χ g - 1` kills its value at `a`. -/
theorem IsCharacterCocycle.sub_one_smul_eq_zero (hc : IsCharacterCocycle w χ T γ a c)
    (hγ : c γ = 0) (g : G) : (χ g - 1) • c a = 0 :=
  hc.2 hγ g

/-- A Ribet cocycle that does not vanish at `γ` is a character cocycle. -/
theorem isCharacterCocycle_of_apply_ne_zero (hc : c ∈ ribetCocycles O V w χ T) (hγ : c γ ≠ 0) :
    IsCharacterCocycle w χ T γ a c :=
  ⟨hc, fun h ↦ absurd h hγ⟩

/-- **Character cocycles are antitone in the vanishing set**: a character cocycle vanishing on
`T` is one vanishing on any `T' ⊆ T`. -/
theorem IsCharacterCocycle.anti {T' : Set G} (hc : IsCharacterCocycle w χ T γ a c)
    (hT : T' ⊆ T) : IsCharacterCocycle w χ T' γ a c :=
  ⟨ribetCocycles_anti hT hc.1, hc.2⟩

/-- If a character cocycle vanishes at `γ` and some `χ g - 1` acts injectively on `V`, it
vanishes at `a`. -/
theorem IsCharacterCocycle.apply_eq_zero_of_isSMulRegular (hc : IsCharacterCocycle w χ T γ a c)
    (hγ : c γ = 0) {g : G} (hg : IsSMulRegular V (χ g - 1)) : c a = 0 :=
  IsSMulRegular.right_eq_zero_of_smul hg (hc.sub_one_smul_eq_zero hγ g)

/-- **An injective map of coefficients preserves and reflects character cocycles**: for `f`
injective, `f ∘ c` is a character cocycle exactly when `c` is. -/
theorem isCharacterCocycle_comp_iff {W : Type*} [AddCommMonoid W] [Module O W] {f : V →ₗ[O] W}
    (hf : Function.Injective f) :
    IsCharacterCocycle w χ T γ a (f ∘ c) ↔ IsCharacterCocycle w χ T γ a c := by
  simp only [isCharacterCocycle_iff, comp_mem_ribetCocycles_iff hf, Function.comp_apply,
    ← map_smul, hf.eq_iff' (map_zero f)]

section FunctionModule

variable {R F E : Type*} [Semiring R] [AddCommMonoid F] [Module O F] [Module R F] [SMul O R]
  [IsScalarTower O R F] [AddCommGroup E] [Module O E]

/-- **Functions of the character relations are character cocycles.** Let `N ⊆ F` be a module of
relations
along `Φ : E → F` and `z : G → E`. Suppose that `N` contains the images under `Φ` of the
cocycle rows `z (g h) - z g - χ g • z h`, of the `z t` for `t ∈ T`, of every combination
`∑_g θ_g • z g` with `∑_g θ_g • w g = 0`, and of the rows `(χ g - 1) • (c₁ • z γ + z a)` for
every `g`. Then every member of the module of functions of `N` with values in `O ⧸ (p)` is a
character cocycle relative to `w` for `χ`, vanishing on `T`, at `γ` and `a`. -/
theorem isCharacterCocycle_of_mem_functionModule {N : Submodule R F} {Φ : E →ₗ[O] F} {z : G → E}
    {c₁ : O} (h_cocycle : ∀ g h, Φ (z (g * h) - z g - χ g • z h) ∈ N)
    (h_T : ∀ t ∈ T, Φ (z t) ∈ N)
    (h_rel : ∀ θ : G →₀ O, Finsupp.linearCombination O w θ = 0 →
      Φ (Finsupp.linearCombination O z θ) ∈ N)
    (h_fix : ∀ g, Φ ((χ g - 1) • (c₁ • z γ + z a)) ∈ N) {p : O}
    {c : G → O ⧸ Ideal.span {p}} (hc : c ∈ N.functionModule Φ z p) :
    IsCharacterCocycle w χ T γ a c := by
  refine ⟨functionModule_le_ribetCocycles h_cocycle h_T h_rel p hc, fun hγ g ↦ ?_⟩
  obtain ⟨Ψ, hΨ, hΨc⟩ := Submodule.mem_functionModule.mp hc
  simpa only [map_smul, map_add, hΨc, hγ, smul_zero, zero_add] using hΨ _ (h_fix g)

end FunctionModule

end Basic

section TiedRows

open _root_.MonoidAlgebra

variable {G O R S M F ι : Type*} [Monoid G] [CommRing O] [Ring R] [Algebra O R] [Ring S]
  [Algebra O S] [AddCommMonoid M] [Module O M] [AddCommGroup F] [Module O F] [Fintype ι]
  [DecidableEq ι]

/-- **Functions of tied rows read on a character are character cocycles.** Let `𝔞` be a left
ideal of `R[G]` modulo which the rows `z g` are coordinates of the `g - 1` in the `gen i - 1`,
which contains `∑_g θ_g • (g - 1)` for every scalar relation `∑_g θ_g • w g = 0` of `w`, and which
contains the multiples `(g - 1) ρ₀` of the tied normalizer `ρ₀` of `(γ, a, c₁)`. Let
`f : R[G] → S` send every `g` to the scalar `χ g`, with `χ γ = 1`, read rows through `f` and then
through a linear map `A`, and let `K` contain the image of every row tied modulo `𝔞`. If every
point of `T` is a generator `gen i` whose unit row `A` sends into `K`, then every function of `K`
along `z` with values in `O ⧸ (p)` is a character cocycle relative to `w` for `χ`, vanishing on
`T`, at `γ` and `a`. -/
theorem isCharacterCocycle_of_mem_functionModule_tiedRows {gen : ι → G} {𝔞 : Ideal R[G]}
    {z : G → ι → R[G]} (hz : ∀ g, ∑ i, z g i * (single (gen i) 1 - 1) - (single g 1 - 1) ∈ 𝔞)
    {w : G → M} (h_rel : ∀ θ : G →₀ O, Finsupp.linearCombination O w θ = 0 →
      Finsupp.linearCombination O (fun g ↦ single g (1 : R) - 1) θ ∈ 𝔞)
    {γ a : G} {c₁ : O} (h_norm : ∀ g, (single g 1 - 1) * tiedNormalizer γ a c₁ ∈ 𝔞)
    (f : R[G] →ₐ[O] S) {χ : G → O} (hχ : ∀ g, f (single g 1) = algebraMap O S (χ g))
    (hγ : χ γ = 1) (A : (ι → S) →ₗ[O] F) {T : Set G} {K : Submodule O F}
    (hT : ∀ t ∈ T, ∃ i, gen i = t ∧ A (Pi.single i 1) ∈ K)
    (hK : ∀ r ∈ MonoidAlgebra.tiedRows gen 𝔞, A (f ∘ r) ∈ K) {p : O}
    {c : G → O ⧸ Ideal.span {p}}
    (hc : c ∈ K.functionModule (A ∘ₗ f.toLinearMap.compLeft ι) z p) :
    IsCharacterCocycle w χ T γ a c := by
  -- The relations of the character step are images of tied rows.
  have hΦ (r : ι → R[G]) : (A ∘ₗ f.toLinearMap.compLeft ι) r = A (f ∘ r) := by
    rw [LinearMap.comp_apply]
    refine congrArg A (funext fun i ↦ ?_)
    rw [LinearMap.compLeft_apply, AlgHom.coe_toLinearMap]
  refine isCharacterCocycle_of_mem_functionModule (c₁ := c₁) (fun g h ↦ ?_) (fun t ht ↦ ?_)
    (fun θ hθ ↦ ?_) (fun g ↦ ?_) hc
  · have e : f ∘ (z (g * h) - z g - χ g • z h) =
        f ∘ (z (g * h) - z g - single g (1 : R) • z h) := by
      funext i
      simp [hχ, Algebra.smul_def (A := S)]
    rw [hΦ, e]
    exact hK _ (MonoidAlgebra.sub_sub_smul_mem_tiedRows (hz _) (hz _) (hz _))
  · obtain ⟨i, rfl, hi⟩ := hT t ht
    have e : f ∘ (z (gen i) - Pi.single i 1) = f ∘ z (gen i) - Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    have h := hK _ (MonoidAlgebra.sub_single_mem_tiedRows_iff.mpr (hz (gen i)))
    rw [e, map_sub] at h
    rw [hΦ]
    simpa using K.add_mem h hi
  · -- The scalar relation `θ`, with coefficients moved to `R[G]`.
    have h := hK _ (MonoidAlgebra.linearCombination_mem_tiedRows
      (θ.mapRange (algebraMap O R[G]) (map_zero _)) Finsupp.support_mapRange (fun g _ ↦ hz g)
      (by rw [Finsupp.linearCombination_mapRange_algebraMap]; exact h_rel θ hθ))
    rwa [hΦ, ← Finsupp.linearCombination_mapRange_algebraMap (A := R[G])]
  · have e : f ∘ ((χ g - 1) • (c₁ • z γ + z a)) =
        f ∘ ((single g (1 : R) - 1) • tiedNormalizerRow z γ a c₁) := by
      have hfγ : f (single γ 1) = 1 := by rw [hχ, hγ, map_one]
      funext i
      simp only [Function.comp_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        f.map_sub_one_mul_tiedNormalizerRow_of_map_single_eq_one hfγ, hχ, map_smul, map_add,
        Algebra.smul_def (A := S) (χ g - 1), map_sub, map_one]
    rw [hΦ, e]
    exact hK _ (smul_tiedNormalizerRow_mem_tiedRows (hz γ) (hz a) (h_norm g))

end TiedRows

end TauCeti
