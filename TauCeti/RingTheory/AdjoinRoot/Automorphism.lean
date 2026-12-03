/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Semiconjugate endomorphisms and automorphisms of `AdjoinRoot`

Let `q : R[X]` be a polynomial over a commutative ring `R`, and let `g` be a ring endomorphism (or
`E`-algebra automorphism) of `AdjoinRoot q` fixing `AdjoinRoot.root q` and semiconjugate along
`AdjoinRoot.of q` to an endomorphism (or `E`-algebra automorphism) `σ` of `R`.

Such a lift `g` is uniquely determined by `σ` and `g (AdjoinRoot.root q)`, its iterates satisfy
`(g ^ n) (of q x) = of q ((σ ^ n) x)`, and whenever `AdjoinRoot.of q` is injective (e.g., when
`R` is a domain and `q.degree ≠ 0`), we have `g ^ n = 1 ↔ σ ^ n = 1` and `orderOf g = orderOf σ`.

## Main results

* `TauCeti.AdjoinRoot.ringHom_eq_of_semiconj_of_root`,
  `TauCeti.AdjoinRoot.algEquiv_eq_of_semiconj_of_root`: uniqueness of a semiconjugate lift.
* `TauCeti.AdjoinRoot.ringHom_pow_apply_of`, `TauCeti.AdjoinRoot.ringHom_pow_eq_one_of_pow_eq_one`,
  `TauCeti.AdjoinRoot.ringHom_pow_eq_one_iff`, `TauCeti.AdjoinRoot.orderOf_ringHom_eq_of_semiconj`:
  iterates, power-triviality, and order equality for semiconjugate ring endomorphisms.
* `TauCeti.AdjoinRoot.algEquiv_pow_apply_of`,
  `TauCeti.AdjoinRoot.algEquiv_pow_eq_one_of_pow_eq_one`,
  `TauCeti.AdjoinRoot.algEquiv_pow_eq_one_iff`,
  `TauCeti.AdjoinRoot.orderOf_algEquiv_eq_of_semiconj`: iterates, power-triviality, and order
  equality for `E`-algebra automorphisms of `AdjoinRoot q`.
* `TauCeti.AdjoinRoot.mapAlgEquiv_semiconj`, `TauCeti.AdjoinRoot.orderOf_mapAlgEquiv`:
  semiconjugacy and order preservation for `AdjoinRoot.mapAlgEquiv σ q q h`.
* `TauCeti.AdjoinRoot.orderOf_algEquiv_eq_of_semiconj_of_degree_ne_zero`,
  `TauCeti.AdjoinRoot.orderOf_algEquiv_eq_prime_of_semiconj`: domain and prime-order cases.

Adapted and generalized from `New.orderOf_eq_of_semiconj` in
`src/Lib/GaloisRep/BaseChange/GlobalRoot.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
(commit `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open AdjoinRoot Polynomial

namespace TauCeti.AdjoinRoot

section RingEndomorphisms

variable {R : Type*} [CommRing R] {q : R[X]}

/-- Two ring endomorphisms of `AdjoinRoot q` semiconjugate along `of q` to `σ` and agreeing on
`root q` are equal. -/
theorem ringHom_eq_of_semiconj_of_root {σ : R → R} {g₁ g₂ : AdjoinRoot q →+* AdjoinRoot q}
    (h₁ : Function.Semiconj (of q) σ g₁) (h₂ : Function.Semiconj (of q) σ g₂)
    (hroot : g₁ (root q) = g₂ (root q)) : g₁ = g₂ :=
  ringHom_ext (RingHom.ext fun x ↦ (h₁ x).symm.trans (h₂ x)) hroot

/-- If `g` is semiconjugate along `of q` to `σ`, then `g ^ n` is semiconjugate to `σ ^ n`. -/
theorem ringHom_pow_apply_of {σ : R →+* R} {g : AdjoinRoot q →+* AdjoinRoot q}
    (hg : Function.Semiconj (of q) σ g) (n : ℕ) (x : R) :
    (g ^ n) (of q x) = of q ((σ ^ n) x) := by
  rw [RingHom.coe_pow, RingHom.coe_pow]
  exact (hg.iterate_right n x).symm

/-- If `g` is semiconjugate along `of q` to `σ`, fixes `root q`, and `σ ^ n = 1`, then
`g ^ n = 1`. -/
theorem ringHom_pow_eq_one_of_pow_eq_one {σ : R →+* R} {g : AdjoinRoot q →+* AdjoinRoot q}
    (hg : Function.Semiconj (of q) σ g) (hroot : g (root q) = root q) {n : ℕ}
    (hσ : σ ^ n = 1) : g ^ n = 1 :=
  ringHom_ext
    (RingHom.ext fun x ↦ by
      simp only [RingHom.comp_apply, ringHom_pow_apply_of hg, hσ, RingHom.one_def,
        RingHom.id_apply])
    (by simp only [RingHom.coe_pow, Function.iterate_fixed hroot, RingHom.one_def,
      RingHom.id_apply])

/-- When `of q` is injective, a ring endomorphism `g` semiconjugate along `of q` to `σ` and fixing
`root q` satisfies `g ^ n = 1 ↔ σ ^ n = 1`. -/
theorem ringHom_pow_eq_one_iff (hof : Function.Injective (of q)) {σ : R →+* R}
    {g : AdjoinRoot q →+* AdjoinRoot q} (hg : Function.Semiconj (of q) σ g)
    (hroot : g (root q) = root q) (n : ℕ) : g ^ n = 1 ↔ σ ^ n = 1 := by
  refine ⟨fun h ↦ RingHom.ext fun x ↦ hof ?_, ringHom_pow_eq_one_of_pow_eq_one hg hroot⟩
  have hx : (g ^ n) (of q x) = of q x := by rw [h, RingHom.one_def, RingHom.id_apply]
  rwa [ringHom_pow_apply_of hg] at hx

/-- When `of q` is injective, a ring endomorphism `g` semiconjugate along `of q` to `σ` and fixing
`root q` has `orderOf g = orderOf σ`. -/
theorem orderOf_ringHom_eq_of_semiconj (hof : Function.Injective (of q)) {σ : R →+* R}
    {g : AdjoinRoot q →+* AdjoinRoot q} (hg : Function.Semiconj (of q) σ g)
    (hroot : g (root q) = root q) : orderOf g = orderOf σ :=
  orderOf_eq_orderOf_iff.mpr (ringHom_pow_eq_one_iff hof hg hroot)

end RingEndomorphisms

section AlgEquivs

variable {E R : Type*} [CommRing E] [CommRing R] [Algebra E R] {q : R[X]}

/-- Two `E`-algebra automorphisms of `AdjoinRoot q` semiconjugate along `of q` to `σ` and agreeing
on `root q` are equal. -/
theorem algEquiv_eq_of_semiconj_of_root {σ : R → R} {g₁ g₂ : AdjoinRoot q ≃ₐ[E] AdjoinRoot q}
    (h₁ : Function.Semiconj (of q) σ g₁) (h₂ : Function.Semiconj (of q) σ g₂)
    (hroot : g₁ (root q) = g₂ (root q)) : g₁ = g₂ :=
  AlgEquiv.ext <| RingHom.congr_fun <|
    ringHom_eq_of_semiconj_of_root (g₁ := (g₁ : AdjoinRoot q →+* AdjoinRoot q))
      (g₂ := (g₂ : AdjoinRoot q →+* AdjoinRoot q)) h₁ h₂ hroot

/-- If `g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q` is semiconjugate along `of q` to `σ : R ≃ₐ[E] R`,
then `(g ^ n) (of q x) = of q ((σ ^ n) x)`. -/
theorem algEquiv_pow_apply_of {σ : R ≃ₐ[E] R} {g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q}
    (hg : Function.Semiconj (of q) σ g) (n : ℕ) (x : R) :
    (g ^ n) (of q x) = of q ((σ ^ n) x) := by
  rw [AlgEquiv.coe_pow, AlgEquiv.coe_pow]
  exact (hg.iterate_right n x).symm

/-- If `g` is semiconjugate along `of q` to `σ`, fixes `root q`, and `σ ^ n = 1`, then
`g ^ n = 1`. -/
theorem algEquiv_pow_eq_one_of_pow_eq_one {σ : R ≃ₐ[E] R} {g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q}
    (hg : Function.Semiconj (of q) σ g) (hroot : g (root q) = root q) {n : ℕ}
    (hσ : σ ^ n = 1) : g ^ n = 1 :=
  AlgEquiv.ext <| RingHom.congr_fun <|
    ringHom_ext (f := ((g ^ n : AdjoinRoot q ≃ₐ[E] AdjoinRoot q) : AdjoinRoot q →+* AdjoinRoot q))
      (g := RingHom.id (AdjoinRoot q))
      (RingHom.ext fun x ↦ by
        simp only [RingHom.comp_apply, RingHom.id_apply, RingHom.coe_coe,
          algEquiv_pow_apply_of hg, hσ, AlgEquiv.one_apply])
      (by simp only [RingHom.id_apply, RingHom.coe_coe, AlgEquiv.coe_pow,
        Function.iterate_fixed hroot])

/-- When `of q` is injective, an `E`-algebra automorphism `g` semiconjugate along `of q` to `σ`
and fixing `root q` satisfies `g ^ n = 1 ↔ σ ^ n = 1`. -/
theorem algEquiv_pow_eq_one_iff (hof : Function.Injective (of q)) {σ : R ≃ₐ[E] R}
    {g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q} (hg : Function.Semiconj (of q) σ g)
    (hroot : g (root q) = root q) (n : ℕ) : g ^ n = 1 ↔ σ ^ n = 1 := by
  refine ⟨fun h ↦ AlgEquiv.ext fun x ↦ hof ?_, algEquiv_pow_eq_one_of_pow_eq_one hg hroot⟩
  have hx : (g ^ n) (of q x) = of q x := by rw [h, AlgEquiv.one_apply]
  rwa [algEquiv_pow_apply_of hg] at hx

/-- When `of q` is injective, an `E`-algebra automorphism `g` semiconjugate along `of q` to `σ`
and fixing `root q` has `orderOf g = orderOf σ`. -/
theorem orderOf_algEquiv_eq_of_semiconj (hof : Function.Injective (of q)) {σ : R ≃ₐ[E] R}
    {g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q} (hg : Function.Semiconj (of q) σ g)
    (hroot : g (root q) = root q) : orderOf g = orderOf σ :=
  orderOf_eq_orderOf_iff.mpr (algEquiv_pow_eq_one_iff hof hg hroot)

/-- `AdjoinRoot.mapAlgEquiv σ q q h` is semiconjugate along `of q` to `σ`. -/
theorem mapAlgEquiv_semiconj (σ : R ≃ₐ[E] R) (h : Associated (q.map (σ : R →+* R)) q) :
    Function.Semiconj (of q) σ (AdjoinRoot.mapAlgEquiv σ q q h) :=
  fun x ↦ by simp only [AdjoinRoot.coe_mapAlgEquiv, map_of]; rfl

/-- When `of q` is injective, `AdjoinRoot.mapAlgEquiv σ q q h` has the same order as `σ`. -/
theorem orderOf_mapAlgEquiv (hof : Function.Injective (of q)) (σ : R ≃ₐ[E] R)
    (h : Associated (q.map (σ : R →+* R)) q) :
    orderOf (AdjoinRoot.mapAlgEquiv σ q q h) = orderOf σ :=
  orderOf_algEquiv_eq_of_semiconj hof (mapAlgEquiv_semiconj σ h)
    (by rw [AdjoinRoot.coe_mapAlgEquiv, map_root])

/-- Over a domain `R` with `q.degree ≠ 0`, any `E`-algebra automorphism `g` of `AdjoinRoot q`
semiconjugate along `of q` to `σ` and fixing `root q` has `orderOf g = orderOf σ`. -/
theorem orderOf_algEquiv_eq_of_semiconj_of_degree_ne_zero [IsDomain R] (hq : q.degree ≠ 0)
    {σ : R ≃ₐ[E] R} {g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q} (hg : Function.Semiconj (of q) σ g)
    (hroot : g (root q) = root q) : orderOf g = orderOf σ :=
  orderOf_algEquiv_eq_of_semiconj (of.injective_of_degree_ne_zero hq) hg hroot

/-- Over a domain `R` with `q.degree ≠ 0`, if `σ : R ≃ₐ[E] R` has prime order `p`, any
`E`-algebra automorphism `g` semiconjugate along `of q` to `σ` and fixing `root q` has order `p`. -/
theorem orderOf_algEquiv_eq_prime_of_semiconj [IsDomain R] (hq : q.degree ≠ 0) {p : ℕ}
    (hp : p.Prime) {σ : R ≃ₐ[E] R} (hσ_pow : σ ^ p = 1) (hσ : σ ≠ 1)
    {g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q} (hg : Function.Semiconj (of q) σ g)
    (hroot : g (root q) = root q) : orderOf g = p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [orderOf_algEquiv_eq_of_semiconj_of_degree_ne_zero hq hg hroot, orderOf_eq_prime hσ_pow hσ]

end AlgEquivs

end TauCeti.AdjoinRoot
