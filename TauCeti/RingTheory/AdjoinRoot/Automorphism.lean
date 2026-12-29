/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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

* `AdjoinRoot.ringHom_eq_of_semiconj_of_root`, `AdjoinRoot.algEquiv_eq_of_semiconj_of_root`:
  uniqueness of a semiconjugate lift.
* `AdjoinRoot.ringHom_pow_apply_of`, `AdjoinRoot.ringHom_pow_eq_one_of_pow_eq_one`,
  `AdjoinRoot.ringHom_pow_eq_one_iff`, `AdjoinRoot.orderOf_ringHom_eq_of_semiconj`,
  `AdjoinRoot.orderOf_ringHom_eq_of_semiconj_of_degree_ne_zero`,
  `AdjoinRoot.orderOf_ringHom_eq_prime_of_semiconj`: iterates, power-triviality, and order equality
  for semiconjugate ring endomorphisms.
* `AdjoinRoot.map_pow_eq_one_of_pow_eq_one`, `AdjoinRoot.sum_map_pow_of`: for `q ∣ q.map σ`,
  `AdjoinRoot.map σ q q h` has period dividing that of `σ`, and trace sums of its iterates on
  `of q a` come from those of `σ`.
* `AdjoinRoot.algEquiv_pow_apply_of`, `AdjoinRoot.algEquiv_pow_eq_one_of_pow_eq_one`,
  `AdjoinRoot.algEquiv_pow_eq_one_iff`, `AdjoinRoot.orderOf_algEquiv_eq_of_semiconj`,
  `AdjoinRoot.orderOf_algEquiv_eq_of_semiconj_of_degree_ne_zero`,
  `AdjoinRoot.orderOf_algEquiv_eq_prime_of_semiconj`: corresponding results for `E`-algebra
  automorphisms of `AdjoinRoot q`, derived directly from the ring-endomorphism API.
* `AdjoinRoot.semiconj_mapAlgEquiv`, `AdjoinRoot.orderOf_mapAlgEquiv`: semiconjugacy and order
  preservation for `AdjoinRoot.mapAlgEquiv σ q q h`.
* `AdjoinRoot.exists_algEquiv_semiconj_of_eval₂_eq_zero`: an automorphism `σ` of a field `L`
  over `E` extends to `AdjoinRoot f`, for `f` irreducible over `L`, with any root of the
  `σ`-conjugate of `f` as the image of the adjoined root.

Adapted and generalized from `New.orderOf_eq_of_semiconj` in
`src/Lib/GaloisRep/BaseChange/GlobalRoot.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
(commit `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial

namespace AdjoinRoot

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
  ringHom_eq_of_semiconj_of_root (σ := id)
    (fun x ↦ by simp only [id_eq, ringHom_pow_apply_of hg, hσ, RingHom.one_def, RingHom.id_apply])
    (fun x ↦ by simp)
    (by simp only [RingHom.coe_pow, Function.iterate_fixed hroot, RingHom.one_def,
      RingHom.id_apply])

/-- If `σ ^ n = 1` and `q ∣ q.map σ`, then the lifted endomorphism
`AdjoinRoot.map σ q q h` satisfies `map σ q q h ^ n = 1`. -/
theorem map_pow_eq_one_of_pow_eq_one {σ : R →+* R} {n : ℕ} (hσ : σ ^ n = 1) (h : q ∣ q.map σ) :
    map σ q q h ^ n = 1 :=
  ringHom_pow_eq_one_of_pow_eq_one (fun a ↦ (map_of σ q q h a).symm) (map_root _ _ _ _) hσ

/-- For `q ∣ q.map σ`, summing the iterates `(AdjoinRoot.map σ q q h) ^ i` applied to `of q a`
equals `of q` applied to the corresponding sum of iterates of `σ`. -/
theorem sum_map_pow_of {σ : R →+* R} (h : q ∣ q.map σ) (s : Finset ℕ) (a : R) :
    ∑ i ∈ s, (map σ q q h ^ i) (of q a) = of q (∑ i ∈ s, (σ ^ i) a) := by
  have hsemi : Function.Semiconj (of q) σ (map σ q q h) := fun x ↦ (map_of σ q q h x).symm
  simp only [ringHom_pow_apply_of hsemi, map_sum]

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

/-- Over a domain `R` with `q.degree ≠ 0`, any ring endomorphism `g` of `AdjoinRoot q` semiconjugate
along `of q` to `σ` and fixing `root q` has `orderOf g = orderOf σ`. -/
theorem orderOf_ringHom_eq_of_semiconj_of_degree_ne_zero [IsDomain R] (hq : q.degree ≠ 0)
    {σ : R →+* R} {g : AdjoinRoot q →+* AdjoinRoot q} (hg : Function.Semiconj (of q) σ g)
    (hroot : g (root q) = root q) : orderOf g = orderOf σ :=
  orderOf_ringHom_eq_of_semiconj (of.injective_of_degree_ne_zero hq) hg hroot

/-- When `of q` is injective, if `σ : R →+* R` has prime order `p`, any ring endomorphism `g`
semiconjugate along `of q` to `σ` and fixing `root q` has order `p`. -/
theorem orderOf_ringHom_eq_prime_of_semiconj (hof : Function.Injective (of q)) {p : ℕ}
    (hp : p.Prime) {σ : R →+* R} (hσ_pow : σ ^ p = 1) (hσ : σ ≠ 1)
    {g : AdjoinRoot q →+* AdjoinRoot q} (hg : Function.Semiconj (of q) σ g)
    (hroot : g (root q) = root q) : orderOf g = p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [orderOf_ringHom_eq_of_semiconj hof hg hroot, orderOf_eq_prime hσ_pow hσ]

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
      (g₂ := (g₂ : AdjoinRoot q →+* AdjoinRoot q))
      (fun x ↦ by simpa using h₁ x) (fun x ↦ by simpa using h₂ x) (by simpa using hroot)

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
    (hσ : σ ^ n = 1) : g ^ n = 1 := by
  have h := ringHom_pow_eq_one_of_pow_eq_one
    (σ := (σ : R →+* R)) (g := (g : AdjoinRoot q →+* AdjoinRoot q))
    (fun x ↦ by simpa using hg x) (by simpa using hroot)
    (RingHom.ext fun x ↦ by
      simpa [RingHom.coe_pow, AlgEquiv.coe_pow, RingHom.one_def] using AlgEquiv.congr_fun hσ x)
  exact AlgEquiv.ext fun x ↦ by
    simpa [RingHom.coe_pow, AlgEquiv.coe_pow, RingHom.one_def] using RingHom.congr_fun h x

/-- When `of q` is injective, an `E`-algebra automorphism `g` semiconjugate along `of q` to `σ`
and fixing `root q` satisfies `g ^ n = 1 ↔ σ ^ n = 1`. -/
theorem algEquiv_pow_eq_one_iff (hof : Function.Injective (of q)) {σ : R ≃ₐ[E] R}
    {g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q} (hg : Function.Semiconj (of q) σ g)
    (hroot : g (root q) = root q) (n : ℕ) : g ^ n = 1 ↔ σ ^ n = 1 :=
  ⟨fun h ↦ AlgEquiv.ext fun x ↦
      hof (by rw [← algEquiv_pow_apply_of hg, h, AlgEquiv.one_apply, AlgEquiv.one_apply]),
    algEquiv_pow_eq_one_of_pow_eq_one hg hroot⟩

/-- When `of q` is injective, an `E`-algebra automorphism `g` semiconjugate along `of q` to `σ`
and fixing `root q` has `orderOf g = orderOf σ`. -/
theorem orderOf_algEquiv_eq_of_semiconj (hof : Function.Injective (of q)) {σ : R ≃ₐ[E] R}
    {g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q} (hg : Function.Semiconj (of q) σ g)
    (hroot : g (root q) = root q) : orderOf g = orderOf σ :=
  orderOf_eq_orderOf_iff.mpr (algEquiv_pow_eq_one_iff hof hg hroot)

/-- `AdjoinRoot.mapAlgEquiv σ q q h` is semiconjugate along `of q` to `σ`. -/
theorem semiconj_mapAlgEquiv (σ : R ≃ₐ[E] R) (h : Associated (q.map (σ : R →+* R)) q) :
    Function.Semiconj (of q) σ (AdjoinRoot.mapAlgEquiv σ q q h) :=
  fun x ↦ by simp [AdjoinRoot.coe_mapAlgEquiv]

/-- When `of q` is injective, `AdjoinRoot.mapAlgEquiv σ q q h` has the same order as `σ`. -/
theorem orderOf_mapAlgEquiv (hof : Function.Injective (of q)) (σ : R ≃ₐ[E] R)
    (h : Associated (q.map (σ : R →+* R)) q) :
    orderOf (AdjoinRoot.mapAlgEquiv σ q q h) = orderOf σ :=
  orderOf_algEquiv_eq_of_semiconj hof (semiconj_mapAlgEquiv σ h)
    (by rw [AdjoinRoot.coe_mapAlgEquiv, map_root])

/-- Over a domain `R` with `q.degree ≠ 0`, any `E`-algebra automorphism `g` of `AdjoinRoot q`
semiconjugate along `of q` to `σ` and fixing `root q` has `orderOf g = orderOf σ`. -/
theorem orderOf_algEquiv_eq_of_semiconj_of_degree_ne_zero [IsDomain R] (hq : q.degree ≠ 0)
    {σ : R ≃ₐ[E] R} {g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q} (hg : Function.Semiconj (of q) σ g)
    (hroot : g (root q) = root q) : orderOf g = orderOf σ :=
  orderOf_algEquiv_eq_of_semiconj (of.injective_of_degree_ne_zero hq) hg hroot

/-- When `of q` is injective, if `σ : R ≃ₐ[E] R` has prime order `p`, any `E`-algebra
automorphism `g` semiconjugate along `of q` to `σ` and fixing `root q` has order `p`. -/
theorem orderOf_algEquiv_eq_prime_of_semiconj (hof : Function.Injective (of q)) {p : ℕ}
    (hp : p.Prime) {σ : R ≃ₐ[E] R} (hσ_pow : σ ^ p = 1) (hσ : σ ≠ 1)
    {g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q} (hg : Function.Semiconj (of q) σ g)
    (hroot : g (root q) = root q) : orderOf g = p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [orderOf_algEquiv_eq_of_semiconj hof hg hroot, orderOf_eq_prime hσ_pow hσ]

end AlgEquivs

/-- **Lifting an automorphism to a simple extension.** Let `σ` be an automorphism of a field `L`
over a commutative ring `E`, let `f` be irreducible over `L`, and let `z` be a root in
`AdjoinRoot f` of the polynomial obtained from `f` by applying `σ` to its coefficients. Then `σ`
extends to an automorphism of `AdjoinRoot f` over `E` that sends the adjoined root to `z`. -/
theorem exists_algEquiv_semiconj_of_eval₂_eq_zero {E L : Type*} [CommRing E] [Field L] [Algebra E L]
    {f : L[X]} [hf : Fact (Irreducible f)] (σ : L ≃ₐ[E] L)
    {z : AdjoinRoot f} (hz : f.eval₂ ((of f).comp (σ : L →+* L)) z = 0) :
    ∃ τ : AdjoinRoot f ≃ₐ[E] AdjoinRoot f, Function.Semiconj (of f) σ τ ∧ τ (root f) = z := by
  let g : L[X] := f.map (σ : L →+* L)
  have hg : Fact (Irreducible g) :=
    ⟨(MulEquiv.irreducible_iff (Polynomial.mapEquiv (σ : L ≃+* L))).2 hf.out⟩
  -- `L[X] / (g) → L[X] / (f)`, `X ↦ z`, is an injective `L`-linear map between spaces of the same
  -- finite dimension.
  let ψ : AdjoinRoot g →ₐ[L] AdjoinRoot f :=
    liftAlgHom g (Algebra.ofId L _) z (by simpa [g, eval₂_map] using hz)
  have : FiniteDimensional L (AdjoinRoot f) := (powerBasis hf.out.ne_zero).finite
  have : FiniteDimensional L (AdjoinRoot g) := (powerBasis hg.out.ne_zero).finite
  have hdim : Module.finrank L (AdjoinRoot g) = Module.finrank L (AdjoinRoot f) := by
    rw [(powerBasis hg.out.ne_zero).finrank, (powerBasis hf.out.ne_zero).finrank, powerBasis_dim,
      powerBasis_dim, natDegree_map]
  have hψ : Function.Bijective ψ := ⟨ψ.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := ψ.toLinearMap)).1
      ψ.injective⟩
  refine ⟨(mapAlgEquiv σ f g (.refl _)).trans ((AlgEquiv.ofBijective ψ hψ).restrictScalars E),
    fun x ↦ ?_, ?_⟩
  · simp [ψ, AdjoinRoot.algebraMap_eq]
  · simp [ψ]

end AdjoinRoot
