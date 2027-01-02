/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.RingHom

import TauCeti.RingTheory.Ideal.Quotient.QuotientMap

/-!
# Adic completions along algebra homomorphisms

Mathlib's `AdicCompletion.map` is functorial in the module for a fixed ring and ideal. This file
makes the completion of a ring functorial in the pair `(S, I)`: an `R`-algebra homomorphism
`f : S →ₐ[R] S'` with `I ≤ f⁻¹ I'` induces an `R`-algebra homomorphism of completions
`AdicCompletion I S →ₐ[R] AdicCompletion I' S'`, and an `R`-algebra isomorphism carrying `I`
onto `I'` induces an isomorphism of completions. This is what is needed to compare the
completions of isomorphic local rings, for instance of two models of the localization of a ring
at a prime.

## Main definitions and results

* `AdicCompletion.factor_evalₐ`: the projections `evalₐ I n` are compatible with the transition
  maps `S ⧸ I ^ n → S ⧸ I ^ m`; in terms of representatives, `AdicCompletion.evalₐ_eq_mk_of_le`.
* `AdicCompletion.toQuotient`: the projection to a quotient by an ideal containing a power
  of the completion ideal, computed using `AdicCompletion.factor_evalₐ`.
* `AdicCompletion.mapₐ`: the map of completions induced by an algebra homomorphism, with
  `AdicCompletion.evalₐ_mapₐ`, `AdicCompletion.mapₐ_of`, its forms
  `AdicCompletion.mapₐ_algebraMap` for the structure maps and
  `AdicCompletion.mapₐ_comp_algebraMap` for ring homomorphisms, `AdicCompletion.mapₐ_congr`, the
  functoriality laws `AdicCompletion.mapₐ_id`, `AdicCompletion.mapₐ_comp`, and
  `AdicCompletion.mapₐ_comm`.
* `AdicCompletion.mapₐ_injective` and `AdicCompletion.mapₐ_bijective`: the map of completions is
  injective, resp. bijective, when all the maps `S ⧸ I ^ n → S' ⧸ I' ^ n` are. For instance a
  ring whose quotients by the powers of `I` agree with those of an `I'`-adically complete ring
  `S'` has completion `S'`.
* `AdicCompletion.mapEquivOfBijective`: the resulting isomorphism of completions when all the
  maps `S ⧸ I ^ n → S' ⧸ I' ^ n` are bijective.
* `AdicCompletion.evalOneₐ_eq_mk_of_evalₐ_one`: passes a representative from `evalₐ I 1` to
  `evalOneₐ I`.
* `AdicCompletion.evalOneₐ_mapₐ`, `AdicCompletion.evalOneₐ_congrₐ`: the induced maps of completions
  modulo the ideals themselves.
* `AdicCompletion.evalOneₐ_eq_zero_iff_forall`: the kernel of the projection onto `S ⧸ I` is the
  inverse limit of the ideals `I / I ^ n`.
* `AdicCompletion.mapEquivOfSpanSingleton`: canonical algebra isomorphism
  `AdicCompletion I S ≃ₐ[R] AdicCompletion (Ideal.span {f ξ}) S'` when `I = Ideal.span {ξ}`, `f`
  is surjective modulo `f ξ`, and `ξ ^ n`-divisibility descends along `f`, with
  `mapEquivOfSpanSingleton_apply`, `evalₐ_mapEquivOfSpanSingleton`, `mapEquivOfSpanSingleton_of`,
  `mapEquivOfSpanSingleton_symm_of`, and `mapEquivOfSpanSingleton_mapₐ`.

## Provenance

`AdicCompletion.mapEquivOfSpanSingleton` and its API are adapted and generalized from
`New.Period.BdRPlus` in `src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
* `AdicCompletion.congrₐ`: the isomorphism of completions induced by an algebra isomorphism,
  with `AdicCompletion.toAlgHom_congrₐ` (it is `mapₐ` of the underlying homomorphism), its pointwise
  form `AdicCompletion.congrₐ_apply`, `AdicCompletion.evalₐ_congrₐ`, `AdicCompletion.congrₐ_of`,
  `AdicCompletion.congrₐ_algebraMap`, and the laws `AdicCompletion.congrₐ_refl`,
  `AdicCompletion.congrₐ_symm` and `AdicCompletion.congrₐ_trans`.
* `IsAdicComplete.liftAlgHomSucc`: the algebra map to an `I`-adically complete ring assembled from
  compatible algebra maps to the quotients `S ⧸ I ^ (n + 1)`, a reindexing of Mathlib's
  `IsAdicComplete.liftAlgHom` convenient when level `0` should be `S ⧸ I` rather than the zero
  ring, with `IsAdicComplete.mk_liftAlgHomSucc`.
-/

public section

namespace AdicCompletion

section Evaluation

variable {S : Type*} [CommRing S] {I : Ideal S}

/-- The projections of the adic completion to `S ⧸ I ^ n` are compatible with the transition maps
`S ⧸ I ^ n → S ⧸ I ^ m` for `m ≤ n`. -/
@[simp]
theorem factor_evalₐ {m n : ℕ} (hle : m ≤ n) (x : AdicCompletion I S) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) (evalₐ I n x) = evalₐ I m x := by
  obtain ⟨c, rfl⟩ := mk_surjective I S x
  simp [AdicCompletion.Ideal.mk_eq_mk I hle]

/-- If the projection of `x` to `S ⧸ I ^ n` is the class of `a`, then so is its projection to
`S ⧸ I ^ m` for every `m ≤ n`. -/
theorem evalₐ_eq_mk_of_le {m n : ℕ} (hle : m ≤ n) {x : AdicCompletion I S} {a : S}
    (h : evalₐ I n x = Ideal.Quotient.mk _ a) : evalₐ I m x = Ideal.Quotient.mk _ a := by
  rw [← factor_evalₐ hle x, h, Ideal.Quotient.factor_mk]

end Evaluation

section Quotient

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- Projection of the `I`-adic completion onto a quotient by an ideal containing a power of `I`.
The map does not depend on the power used to construct it. -/
noncomputable def toQuotient {K : Ideal R} (hK : ∃ n : ℕ, I ^ n ≤ K) :
    AdicCompletion I R →+* R ⧸ K :=
  (Ideal.Quotient.factor hK.choose_spec).comp (evalₐ I hK.choose).toRingHom

/-- The projection to an open ideal quotient can be computed at any sufficiently deep level. -/
theorem toQuotient_eq {K : Ideal R} (hK : ∃ n : ℕ, I ^ n ≤ K) {n : ℕ} (hn : I ^ n ≤ K) :
    toQuotient I hK = (Ideal.Quotient.factor hn).comp (evalₐ I n).toRingHom := by
  ext x
  have h₁ := factor_evalₐ (I := I) (le_max_left hK.choose n) x
  have h₂ := factor_evalₐ (I := I) (le_max_right hK.choose n) x
  unfold toQuotient
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [← h₁, ← h₂, Ideal.Quotient.factor_comp_apply, Ideal.Quotient.factor_comp_apply]

/-- On elements of the original ring, projection to a quotient is the quotient map. -/
@[simp]
theorem toQuotient_of {K : Ideal R} (hK : ∃ n : ℕ, I ^ n ≤ K) (r : R) :
    toQuotient I hK (of I R r) = Ideal.Quotient.mk K r := by
  simp [toQuotient]

/-- Projection onto open ideal quotients commutes with reduction. The larger ideal
contains the same power as the smaller one. -/
@[simp]
theorem factor_toQuotient {K L : Ideal R} (hK : ∃ n : ℕ, I ^ n ≤ K)
    (hKL : K ≤ L) (x : AdicCompletion I R) :
    Ideal.Quotient.factor hKL (toQuotient I hK x) =
      toQuotient I ⟨hK.choose, hK.choose_spec.trans hKL⟩ x := by
  rw [toQuotient_eq I hK hK.choose_spec,
    toQuotient_eq I _ (hK.choose_spec.trans hKL)]
  simp only [RingHom.comp_apply, Ideal.Quotient.factor_comp_apply]

/-- The projection onto a power quotient is the usual evaluation map. -/
@[simp]
theorem toQuotient_pow (n : ℕ) (h : ∃ k : ℕ, I ^ k ≤ I ^ n) :
    toQuotient I h = (evalₐ I n : AdicCompletion I R →+* R ⧸ I ^ n) := by
  simp [toQuotient_eq I h le_rfl]

end Quotient

variable {R S S' S'' : Type*} [CommRing R] [CommRing S] [CommRing S'] [CommRing S'']
  [Algebra R S] [Algebra R S'] [Algebra R S''] {I : Ideal S} {I' : Ideal S'} {I'' : Ideal S''}

private theorem mapₐ_aux (f : S →ₐ[R] S') (hf : I ≤ I'.comap f) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hle)).comp
        ((Ideal.quotientMapₐ (I' ^ n) f
          ((Ideal.pow_right_mono hf n).trans (Ideal.le_comap_pow _ n))).comp
          ((evalₐ I n).restrictScalars R)) =
      (Ideal.quotientMapₐ (I' ^ m) f
          ((Ideal.pow_right_mono hf m).trans (Ideal.le_comap_pow _ m))).comp
        ((evalₐ I m).restrictScalars R) := by
  ext x
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, ← factor_evalₐ hle x]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
  simp [← hy]

/-- An `R`-algebra homomorphism `f : S →ₐ[R] S'` with `I ≤ f⁻¹ I'` induces an `R`-algebra
homomorphism `AdicCompletion I S →ₐ[R] AdicCompletion I' S'`, reducing modulo `I' ^ n` to the map
`S ⧸ I ^ n → S' ⧸ I' ^ n` induced by `f`. -/
noncomputable def mapₐ (f : S →ₐ[R] S') (hf : I ≤ I'.comap f) :
    AdicCompletion I S →ₐ[R] AdicCompletion I' S' :=
  liftAlgHom I' (fun n ↦ (Ideal.quotientMapₐ (I' ^ n) f
      ((Ideal.pow_right_mono hf n).trans (Ideal.le_comap_pow _ n))).comp
      ((evalₐ I n).restrictScalars R)) (mapₐ_aux f hf)

/-- Modulo `I' ^ n`, the map of completions `mapₐ f hf` is the map `S ⧸ I ^ n → S' ⧸ I' ^ n`
induced by `f`. -/
@[simp]
theorem evalₐ_mapₐ (f : S →ₐ[R] S') (hf : I ≤ I'.comap f) (n : ℕ) (x : AdicCompletion I S) :
    evalₐ I' n (mapₐ f hf x) = Ideal.quotientMap (I' ^ n) f.toRingHom
      ((Ideal.pow_right_mono hf n).trans (Ideal.le_comap_pow _ n)) (evalₐ I n x) :=
  evalₐ_liftAlgHom _ _ (mapₐ_aux f hf) _ _

/-- The map of completions extends `f` along the canonical maps `S → AdicCompletion I S` and
`S' → AdicCompletion I' S'`. -/
@[simp]
theorem mapₐ_of (f : S →ₐ[R] S') (hf : I ≤ I'.comap f) (x : S) :
    mapₐ f hf (of I S x) = of I' S' (f x) :=
  ext_evalₐ fun n ↦ by simp

/-- The form of `AdicCompletion.mapₐ_of` for the structure maps of the completions. -/
@[simp]
theorem mapₐ_algebraMap (f : S →ₐ[R] S') (hf : I ≤ I'.comap f) (x : S) :
    mapₐ f hf (algebraMap S (AdicCompletion I S) x) =
      algebraMap S' (AdicCompletion I' S') (f x) := by
  simp only [algebraMap_apply, Algebra.algebraMap_self_apply, mapₐ_of]

/-- The map of completions induced by `f` restricts to `f`, as an equality of ring homomorphisms
`S → AdicCompletion I' S'`. -/
theorem mapₐ_comp_algebraMap (f : S →ₐ[R] S') (hf : I ≤ I'.comap f) :
    (mapₐ f hf : AdicCompletion I S →+* AdicCompletion I' S').comp
        (algebraMap S (AdicCompletion I S)) =
      (algebraMap S' (AdicCompletion I' S')).comp (f : S →+* S') :=
  RingHom.ext (mapₐ_algebraMap f hf)

omit [CommRing R] [Algebra R S] [Algebra R S'] in
/-- Pointwise-equal algebra homomorphisms (possibly over distinct base rings `R₁` and `R₂`) induce
the same map on adic completions. -/
theorem mapₐ_congr {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] [Algebra R₁ S] [Algebra R₁ S']
    [Algebra R₂ S] [Algebra R₂ S'] {f₁ : S →ₐ[R₁] S'} {f₂ : S →ₐ[R₂] S'}
    {hf₁ : I ≤ I'.comap f₁} {hf₂ : I ≤ I'.comap f₂} (h : ∀ s, f₁ s = f₂ s)
    (x : AdicCompletion I S) :
    mapₐ f₁ hf₁ x = mapₐ f₂ hf₂ x :=
  ext_evalₐ fun n ↦ by
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
    simp [← hs, h s]

/-- The map of completions is injective if every map `S ⧸ I ^ n → S' ⧸ I' ^ n` induced by `f` is
injective. -/
theorem mapₐ_injective (f : S →ₐ[R] S') (hf : I ≤ I'.comap f)
    (h : ∀ n, Function.Injective (Ideal.quotientMap (I' ^ n) f.toRingHom
      ((Ideal.pow_right_mono hf n).trans (Ideal.le_comap_pow _ n)))) :
    Function.Injective (mapₐ f hf) := fun x y hxy ↦
  ext_evalₐ fun n ↦ h n (by simpa using congrArg (evalₐ I' n) hxy)

/-- **Completions agree when all the quotients do.** The map of completions is bijective if every
map `S ⧸ I ^ n → S' ⧸ I' ^ n` induced by `f` is bijective. -/
theorem mapₐ_bijective (f : S →ₐ[R] S') (hf : I ≤ I'.comap f)
    (h : ∀ n, Function.Bijective (Ideal.quotientMap (I' ^ n) f.toRingHom
      ((Ideal.pow_right_mono hf n).trans (Ideal.le_comap_pow _ n)))) :
    Function.Bijective (mapₐ f hf) := by
  refine ⟨mapₐ_injective f hf fun n ↦ (h n).1, fun y ↦ ?_⟩
  -- The inverses of the maps of quotients are compatible, so they lift to the completion.
  let e (n : ℕ) := RingEquiv.ofBijective _ (h n)
  let g (n : ℕ) : AdicCompletion I' S' →+* S ⧸ I ^ n :=
    (e n).symm.toRingHom.comp (evalₐ I' n).toRingHom
  have hg {m n : ℕ} (hle : m ≤ n) : (Ideal.Quotient.factorPow I hle).comp (g n) = g m := by
    ext z
    apply (e m).injective
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective ((e n).symm (evalₐ I' n z))
    have hz : evalₐ I' n z = Ideal.Quotient.mk (I' ^ n) (f s) := by
      rw [← (e n).apply_symm_apply (evalₐ I' n z), ← hs]
      simp [e]
    simp only [g, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [← hs, ← factor_evalₐ hle z, hz]
    simp [e]
  refine ⟨liftRingHom I g hg y, ext_evalₐ fun n ↦ ?_⟩
  rw [evalₐ_mapₐ, evalₐ_liftRingHom]
  exact (e n).apply_symm_apply _

/-- The isomorphism of completions induced by an algebra homomorphism `f` such that every map
`S ⧸ I ^ n → S' ⧸ I' ^ n` induced by `f` is bijective. -/
noncomputable def mapEquivOfBijective (f : S →ₐ[R] S') (hf : I ≤ I'.comap f)
    (h : ∀ n, Function.Bijective (Ideal.quotientMap (I' ^ n) f.toRingHom
      ((Ideal.pow_right_mono hf n).trans (Ideal.le_comap_pow _ n)))) :
    AdicCompletion I S ≃ₐ[R] AdicCompletion I' S' :=
  AlgEquiv.ofBijective (mapₐ f hf) (mapₐ_bijective f hf h)

@[simp]
theorem mapEquivOfBijective_apply (f : S →ₐ[R] S') (hf : I ≤ I'.comap f)
    (h : ∀ n, Function.Bijective (Ideal.quotientMap (I' ^ n) f.toRingHom
      ((Ideal.pow_right_mono hf n).trans (Ideal.le_comap_pow _ n))))
    (x : AdicCompletion I S) :
    mapEquivOfBijective f hf h x = mapₐ f hf x :=
  (rfl)

/-- The identity of `S` induces the identity of `AdicCompletion I S`. -/
@[simp]
theorem mapₐ_id (hf : I ≤ I.comap (AlgHom.id R S)) :
    mapₐ (AlgHom.id R S) hf = AlgHom.id R (AdicCompletion I S) :=
  AlgHom.ext fun x ↦ ext_evalₐ fun n ↦ by
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
    simp [← hy]

/-- The map of completions induced by a composite is the composite of the induced maps. -/
theorem mapₐ_comp (g : S' →ₐ[R] S'') (hg : I' ≤ I''.comap g) (f : S →ₐ[R] S')
    (hf : I ≤ I'.comap f) :
    (mapₐ g hg).comp (mapₐ f hf) = mapₐ (g.comp f) (hf.trans (Ideal.comap_mono hg)) :=
  AlgHom.ext fun x ↦ ext_evalₐ fun n ↦ by
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
    simp [← hy]

/-- Pointwise form of `AdicCompletion.mapₐ_comp`. -/
@[simp]
theorem mapₐ_mapₐ (g : S' →ₐ[R] S'') (hg : I' ≤ I''.comap g) (f : S →ₐ[R] S')
    (hf : I ≤ I'.comap f) (x : AdicCompletion I S) :
    mapₐ g hg (mapₐ f hf x) = mapₐ (g.comp f) (hf.trans (Ideal.comap_mono hg)) x :=
  DFunLike.congr_fun (mapₐ_comp g hg f hf) x

/-- `AdicCompletion.mapₐ` respects a general commuting square of algebra homomorphisms. -/
theorem mapₐ_comm {T T' : Type*} [CommRing T] [CommRing T'] [Algebra R T] [Algebra R T']
    {J : Ideal T} {J' : Ideal T'} (g : S →ₐ[R] S') (hg : I ≤ I'.comap g)
    (g' : T →ₐ[R] T') (hg' : J ≤ J'.comap g') (σ : S →ₐ[R] T) (hσ : I ≤ J.comap σ)
    (τ : S' →ₐ[R] T') (hτ : I' ≤ J'.comap τ) (h : ∀ x, τ (g x) = g' (σ x))
    (z : AdicCompletion I S) :
    mapₐ g' hg' (mapₐ σ hσ z) = mapₐ τ hτ (mapₐ g hg z) :=
  (mapₐ_mapₐ g' hg' σ hσ z).trans
    ((mapₐ_congr (fun x ↦ (h x).symm) z).trans (mapₐ_mapₐ τ hτ g hg z).symm)

/-- An `R`-algebra isomorphism `e : S ≃ₐ[R] S'` carrying `I` onto `I'` induces an `R`-algebra
isomorphism `AdicCompletion I S ≃ₐ[R] AdicCompletion I' S'`. -/
noncomputable def congrₐ (e : S ≃ₐ[R] S') (he : I.map e = I') :
    AdicCompletion I S ≃ₐ[R] AdicCompletion I' S' :=
  AlgEquiv.ofAlgHom (mapₐ (e : S →ₐ[R] S') (he ▸ Ideal.le_comap_map))
    (mapₐ (e.symm : S' →ₐ[R] S) (he ▸ (Ideal.comap_symm (e : S ≃+* S')).ge))
    (AlgHom.ext fun x ↦ ext_evalₐ fun n ↦ by
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (evalₐ I' n x)
      simp [← hy])
    (AlgHom.ext fun x ↦ ext_evalₐ fun n ↦ by
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
      simp [← hy])

/-- As an algebra homomorphism, `congrₐ e he` is the map of completions induced by `e`. -/
@[simp]
theorem toAlgHom_congrₐ (e : S ≃ₐ[R] S') (he : I.map e = I') :
    (congrₐ e he : AdicCompletion I S →ₐ[R] AdicCompletion I' S') =
      mapₐ (e : S →ₐ[R] S') (he ▸ Ideal.le_comap_map) :=
  AlgHom.ext fun _ ↦ rfl

/-- Pointwise form of `AdicCompletion.toAlgHom_congrₐ`. -/
theorem congrₐ_apply (e : S ≃ₐ[R] S') (he : I.map e = I') (x : AdicCompletion I S) :
    congrₐ e he x = mapₐ (e : S →ₐ[R] S') (he ▸ Ideal.le_comap_map) x :=
  DFunLike.congr_fun (toAlgHom_congrₐ e he) x

/-- The identity isomorphism of `S` induces the identity isomorphism of `AdicCompletion I S`. -/
@[simp]
theorem congrₐ_refl (he : I.map (AlgEquiv.refl : S ≃ₐ[R] S) = I) :
    congrₐ AlgEquiv.refl he = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective (mapₐ_id fun _ h ↦ h)

/-- The inverse of `congrₐ e he` is the isomorphism of completions induced by `e.symm`. -/
@[simp]
theorem congrₐ_symm (e : S ≃ₐ[R] S') (he : I.map e = I') :
    (congrₐ e he).symm = congrₐ e.symm (he ▸ Ideal.map_of_equiv (e : S ≃+* S')) :=
  AlgEquiv.ext fun _ ↦ rfl

/-- The isomorphism of completions induced by a composite is the composite of the induced
isomorphisms. -/
@[simp]
theorem congrₐ_trans (e : S ≃ₐ[R] S') (he : I.map e = I') (e' : S' ≃ₐ[R] S'')
    (he' : I'.map e' = I'') :
    (congrₐ e he).trans (congrₐ e' he') =
      congrₐ (e.trans e') (by
        subst he he'; exact (Ideal.map_map (e : S →+* S') (e' : S' →+* S'')).symm) :=
  AlgEquiv.coe_toAlgHom_injective
    (mapₐ_comp (e' : S' →ₐ[R] S'') (he' ▸ Ideal.le_comap_map) (e : S →ₐ[R] S')
      (he ▸ Ideal.le_comap_map))

/-- Pointwise form of `AdicCompletion.congrₐ_trans`. -/
@[simp]
theorem congrₐ_congrₐ (e : S ≃ₐ[R] S') (he : I.map e = I') (e' : S' ≃ₐ[R] S'')
    (he' : I'.map e' = I'') (x : AdicCompletion I S) :
    congrₐ e' he' (congrₐ e he x) =
      congrₐ (e.trans e') (by
        subst he he'; exact (Ideal.map_map (e : S →+* S') (e' : S' →+* S'')).symm) x :=
  DFunLike.congr_fun (congrₐ_trans e he e' he') x

/-- The isomorphism of completions extends `e` along the canonical maps into the completions. -/
@[simp]
theorem congrₐ_of (e : S ≃ₐ[R] S') (he : I.map e = I') (x : S) :
    congrₐ e he (of I S x) = of I' S' (e x) :=
  mapₐ_of (e : S →ₐ[R] S') (he ▸ Ideal.le_comap_map) x

/-- The form of `AdicCompletion.congrₐ_of` for the structure maps of the completions. -/
@[simp]
theorem congrₐ_algebraMap (e : S ≃ₐ[R] S') (he : I.map e = I') (x : S) :
    congrₐ e he (algebraMap S (AdicCompletion I S) x) =
      algebraMap S' (AdicCompletion I' S') (e x) := by
  rw [congrₐ_apply, mapₐ_algebraMap, AlgEquiv.coe_toAlgHom]

/-- Modulo `I' ^ n`, the isomorphism of completions `congrₐ e he` is the map
`S ⧸ I ^ n → S' ⧸ I' ^ n` induced by `e`. -/
@[simp]
theorem evalₐ_congrₐ (e : S ≃ₐ[R] S') (he : I.map e = I') (n : ℕ) (x : AdicCompletion I S) :
    evalₐ I' n (congrₐ e he x) = Ideal.quotientMap (I' ^ n) (e : S →+* S')
      ((Ideal.pow_right_mono (he ▸ Ideal.le_comap_map) n).trans (Ideal.le_comap_pow _ n))
      (evalₐ I n x) :=
  evalₐ_mapₐ (e : S →ₐ[R] S') (he ▸ Ideal.le_comap_map) n x

/-- Modulo `I ^ n`, the inverse of `congrₐ e he` is the map `S' ⧸ I' ^ n → S ⧸ I ^ n` induced
by `e.symm`. -/
theorem evalₐ_congrₐ_symm (e : S ≃ₐ[R] S') (he : I.map e = I') (n : ℕ)
    (x : AdicCompletion I' S') :
    evalₐ I n ((congrₐ e he).symm x) = Ideal.quotientMap (I ^ n) (e.symm : S' →+* S)
      ((Ideal.pow_right_mono (he ▸ (Ideal.comap_symm (e : S ≃+* S')).ge) n).trans
        (Ideal.le_comap_pow _ n))
      (evalₐ I' n x) :=
  evalₐ_mapₐ (e.symm : S' →ₐ[R] S) (he ▸ (Ideal.comap_symm (e : S ≃+* S')).ge) n x

/-- The inverse of `congrₐ e he` extends `e.symm` along the canonical maps into the
completions. -/
theorem congrₐ_symm_of (e : S ≃ₐ[R] S') (he : I.map e = I') (x : S') :
    (congrₐ e he).symm (of I' S' x) = of I S (e.symm x) :=
  mapₐ_of (e.symm : S' →ₐ[R] S) (he ▸ (Ideal.comap_symm (e : S ≃+* S')).ge) x

/-- If `evalₐ I 1 z = Ideal.Quotient.mk (I ^ 1) x`, then `evalOneₐ I z = Ideal.Quotient.mk I x`. -/
theorem evalOneₐ_eq_mk_of_evalₐ_one {z : AdicCompletion I S} {x : S}
    (hx : evalₐ I 1 z = Ideal.Quotient.mk (I ^ 1) x) :
    evalOneₐ I z = Ideal.Quotient.mk I x := by
  rw [← factorₐ_evalₐ_one, hx]
  exact Ideal.Quotient.factor_mk (le_of_eq (pow_one _)) x

/-- Modulo `I'`, the map of completions `mapₐ f hf` is the map `S ⧸ I → S' ⧸ I'` induced by `f`. -/
@[simp]
theorem evalOneₐ_mapₐ (f : S →ₐ[R] S') (hf : I ≤ I'.comap f) (x : AdicCompletion I S) :
    evalOneₐ I' (mapₐ f hf x) = Ideal.quotientMap I' (f : S →+* S') hf (evalOneₐ I x) := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (evalₐ I 1 x)
  rw [evalOneₐ_eq_mk_of_evalₐ_one hy.symm, Ideal.quotientMap_mk]
  exact evalOneₐ_eq_mk_of_evalₐ_one (by rw [evalₐ_mapₐ, ← hy, Ideal.quotientMap_mk]; simp)

/-- Modulo `I'`, the isomorphism of completions `congrₐ e he` is the map `S ⧸ I → S' ⧸ I'` induced
by `e`. -/
@[simp]
theorem evalOneₐ_congrₐ (e : S ≃ₐ[R] S') (he : I.map e = I') (x : AdicCompletion I S) :
    evalOneₐ I' (congrₐ e he x) =
      Ideal.quotientMap I' (e : S →+* S') (he ▸ Ideal.le_comap_map) (evalOneₐ I x) :=
  evalOneₐ_mapₐ (e : S →ₐ[R] S') (he ▸ Ideal.le_comap_map) x

/-- **The kernel of the projection onto `S ⧸ I` is the inverse limit of the `I / I ^ n`**: an
element of the completion vanishes modulo `I` if and only if each of its reductions lies in the
ideal `I / I ^ n` of `S ⧸ I ^ n`. -/
theorem evalOneₐ_eq_zero_iff_forall {x : AdicCompletion I S} :
    evalOneₐ I x = 0 ↔ ∀ n, evalₐ I n x ∈ I.map (Ideal.Quotient.mk (I ^ n)) := by
  refine ⟨fun hx n ↦ ?_, fun h ↦ ?_⟩
  · obtain rfl | hn := n.eq_zero_or_pos
    · have : Subsingleton (S ⧸ I ^ 0) := Ideal.Quotient.subsingleton_iff.2 (by simp)
      exact Subsingleton.elim 0 (evalₐ I 0 x) ▸ zero_mem _
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
    have hr₁ := evalOneₐ_eq_mk_of_evalₐ_one (evalₐ_eq_mk_of_le hn hr.symm)
    rw [← hr]
    exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.1 (hr₁.symm.trans hx))
  · have h₁ : I.map (Ideal.Quotient.mk (I ^ 1)) = ⊥ := by
      rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker, pow_one]
    have h₂ : evalₐ I 1 x = 0 := by simpa [h₁] using h 1
    rw [← factorₐ_evalₐ_one, h₂, _root_.map_zero]

section MapEquivOfSpanSingleton

variable {I : Ideal S} (f : S →ₐ[R] S') {ξ : S} (hI : I = Ideal.span {ξ})
  (hsurj : ∀ y : S', ∃ x : S, f ξ ∣ y - f x)
  (hdvd : ∀ (n : ℕ) (x : S), f ξ ^ n ∣ f x → ξ ^ n ∣ x)

include hI hsurj hdvd in
/-- If `I = Ideal.span {ξ}`, `f : S →ₐ[R] S'` is surjective modulo `f ξ`, and `ξ ^ n`-divisibility
descends along `f` for every `n`, then `AdicCompletion.mapₐ f` is an `R`-algebra isomorphism
`AdicCompletion I S ≃ₐ[R] AdicCompletion (Ideal.span {f ξ}) S'`. -/
noncomputable def mapEquivOfSpanSingleton :
    AdicCompletion I S ≃ₐ[R] AdicCompletion (Ideal.span {f ξ}) S' :=
  AlgEquiv.ofBijective
    (mapₐ f (hI ▸ (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span rfl)))
    (mapₐ_bijective f _ fun n ↦
      Ideal.quotientMap_pow_bijective f.toRingHom hI hsurj n (hdvd n))

/-- `mapEquivOfSpanSingleton` agrees pointwise with `AdicCompletion.mapₐ f`. -/
theorem mapEquivOfSpanSingleton_apply (z : AdicCompletion I S) :
    mapEquivOfSpanSingleton f hI hsurj hdvd z =
      mapₐ f (hI ▸ (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span rfl)) z :=
  AlgEquiv.ofBijective_apply _ _ z

/-- `mapEquivOfSpanSingleton` intertwines `AdicCompletion.evalₐ` with `Ideal.quotientMap`. -/
@[simp]
theorem evalₐ_mapEquivOfSpanSingleton (n : ℕ) (z : AdicCompletion I S) :
    evalₐ (Ideal.span {f ξ}) n (mapEquivOfSpanSingleton f hI hsurj hdvd z) =
      Ideal.quotientMap (Ideal.span {f ξ} ^ n) f.toRingHom
        ((Ideal.pow_right_mono
          (hI ▸ (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span rfl)) n).trans
          (Ideal.le_comap_pow f.toRingHom n))
        (evalₐ I n z) :=
  evalₐ_mapₐ f (hI ▸ (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span rfl)) n z

/-- `mapEquivOfSpanSingleton` intertwines the canonical maps `AdicCompletion.of` along `f`. -/
@[simp]
theorem mapEquivOfSpanSingleton_of (x : S) :
    mapEquivOfSpanSingleton f hI hsurj hdvd (of I S x) = of (Ideal.span {f ξ}) S' (f x) :=
  mapₐ_of f (hI ▸ (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span rfl)) x

/-- The inverse of `mapEquivOfSpanSingleton` sends `of _ S' (f x)` back to `of I S x`. -/
@[simp]
theorem mapEquivOfSpanSingleton_symm_of (x : S) :
    (mapEquivOfSpanSingleton f hI hsurj hdvd).symm (of (Ideal.span {f ξ}) S' (f x)) = of I S x :=
  (mapEquivOfSpanSingleton f hI hsurj hdvd).injective (by simp)

/-- Compatibility of `mapEquivOfSpanSingleton` with commuting endomorphisms via `mapₐ_comm`. -/
theorem mapEquivOfSpanSingleton_mapₐ (σ : S →ₐ[R] S) (σ' : S' →ₐ[R] S')
    (hcomm : ∀ x, σ' (f x) = f (σ x)) (hσ : I ≤ I.comap σ)
    (hσ' : Ideal.span {f ξ} ≤ (Ideal.span {f ξ}).comap σ') (z : AdicCompletion I S) :
    mapEquivOfSpanSingleton f hI hsurj hdvd (mapₐ σ hσ z) =
      mapₐ σ' hσ' (mapEquivOfSpanSingleton f hI hsurj hdvd z) :=
  mapₐ_comm f (hI ▸ (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span rfl))
    f (hI ▸ (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span rfl))
    σ hσ σ' hσ' hcomm z

end MapEquivOfSpanSingleton

end AdicCompletion

namespace IsAdicComplete

variable {R S A : Type*} [CommRing R] [CommRing S] [Algebra R S] (I : Ideal S) [CommRing A]
  [Algebra R A] (f : ∀ n : ℕ, A →ₐ[R] S ⧸ I ^ (n + 1))
  (hf : ∀ {m n : ℕ} (h : m ≤ n),
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (I := I) (Nat.succ_le_succ h))).comp (f n) =
      f m)

include hf in
/-- A family of algebra maps to the quotients `S ⧸ I ^ (n + 1)`, compatible with the transitions,
gives a family to the quotients `S ⧸ I ^ n`, compatible as in `IsAdicComplete.liftAlgHom`. -/
private theorem factorₐ_comp_factorₐ_comp {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (I := I) h)).comp
        ((Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right n.le_succ)).comp (f n)) =
      (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right m.le_succ)).comp (f m) := by
  rw [← hf h, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, Ideal.Quotient.factorₐ_comp,
    Ideal.Quotient.factorₐ_comp]

variable [IsAdicComplete I S]

/-- The algebra map to an `I`-adically complete ring assembled from compatible algebra maps to its
quotients `S ⧸ I ^ (n + 1)`. This is Mathlib's `IsAdicComplete.liftAlgHom`, reindexed so that the
family starts at `S ⧸ I`. -/
noncomputable def liftAlgHomSucc : A →ₐ[R] S :=
  liftAlgHom I (fun n ↦ (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right n.le_succ)).comp (f n))
    (factorₐ_comp_factorₐ_comp I f hf)

/-- Modulo `I ^ (n + 1)`, the map `liftAlgHomSucc I f hf` is `f n`. -/
@[simp]
theorem mk_liftAlgHomSucc (n : ℕ) (x : A) :
    Ideal.Quotient.mk (I ^ (n + 1)) (liftAlgHomSucc I f hf x) = f n x := by
  rw [liftAlgHomSucc, mk_liftAlgHom _ _ (factorₐ_comp_factorₐ_comp I f hf), AlgHom.comp_apply,
    ← hf n.le_succ, AlgHom.comp_apply]

end IsAdicComplete
