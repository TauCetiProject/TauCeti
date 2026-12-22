/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.Algebra.Subalgebra.Equalizer
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.Algebra.Subalgebra.Prod

/-!
# Homomorphisms from an algebra with a triangular decomposition

Let `W` be an algebra with homomorphisms `iN`, `iT`, `iP` from algebras `N`, `T`, `P`, such that
multiplication `n ⊗ t ⊗ p ↦ iN n * iT t * iP p` is a bijection `N ⊗ T ⊗ P → W`. Enveloping algebras
of finite-dimensional split semisimple Lie algebras in characteristic zero and their quantized
versions are of this form, with `N` and `P` the negative and positive halves and `T` the toral part.

This file shows that homomorphisms `ρN`, `ρT`, `ρP` from the three parts to an algebra `C` come from
a unique homomorphism `W → C`, if they respect the rules for moving generators of `T` past
generators of `N`, generators of `P` past generators of `T`, and generators of `P` past generators
of `N`. The relations inside `N`, `T` and `P` need not be known.

## Main definitions

* `AlgHom.triangularMap`: the multiplication map `N ⊗ (T ⊗ P) → W`.

## Main results

* `Function.Surjective.linearMap_ext_of_triangularMap`: if the multiplication map is surjective,
  linear maps from `W` are determined by their values on the products `iN n * (iT t * iP p)`.
* `Function.Bijective.existsUnique_algHom_of_triangularMap`: the extension theorem.
-/

public section

open TensorProduct

variable {R N T P W C : Type*} [CommSemiring R] [Semiring N] [Semiring T] [Semiring P] [Semiring W]
  [Semiring C] [Algebra R N] [Algebra R T] [Algebra R P] [Algebra R W] [Algebra R C]

/-- The multiplication map `n ⊗ (t ⊗ p) ↦ iN n * (iT t * iP p)`. -/
noncomputable def AlgHom.triangularMap (iN : N →ₐ[R] W) (iT : T →ₐ[R] W) (iP : P →ₐ[R] W) :
    N ⊗[R] (T ⊗[R] P) →ₗ[R] W :=
  LinearMap.mul' R W ∘ₗ TensorProduct.map iN.toLinearMap
    (LinearMap.mul' R W ∘ₗ TensorProduct.map iT.toLinearMap iP.toLinearMap)

@[simp]
theorem AlgHom.triangularMap_tmul (iN : N →ₐ[R] W) (iT : T →ₐ[R] W) (iP : P →ₐ[R] W) (n : N)
    (t : T) (p : P) : iN.triangularMap iT iP (n ⊗ₜ (t ⊗ₜ p)) = iN n * (iT t * iP p) := by
  simp [triangularMap]

variable {iN : N →ₐ[R] W} {iT : T →ₐ[R] W} {iP : P →ₐ[R] W} {ρN : N →ₐ[R] C} {ρT : T →ₐ[R] C}
  {ρP : P →ₐ[R] C}

/-- If the multiplication map `N ⊗ (T ⊗ P) → W` is surjective, then two linear maps from `W` that
agree on the products `iN n * (iT t * iP p)` are equal. -/
theorem Function.Surjective.linearMap_ext_of_triangularMap {M : Type*} [AddCommMonoid M]
    [Module R M] (hsurj : Function.Surjective (iN.triangularMap iT iP)) {f g : W →ₗ[R] M}
    (h : ∀ n t p, f (iN n * (iT t * iP p)) = g (iN n * (iT t * iP p))) : f = g := by
  refine (LinearMap.cancel_right hsurj).1 ?_
  ext n t p
  simpa using h n t p

namespace TauCeti

section Linear

variable {Φ : W →ₗ[R] C} (hΦ : ∀ n t p, Φ (iN n * (iT t * iP p)) = ρN n * (ρT t * ρP p))
  {sN : Set N} (hsN : Algebra.adjoin R sN = ⊤) {sP : Set P}
  (hsurj : Function.Surjective (iN.triangularMap iT iP))

include hΦ hsurj in
private theorem map_iN_mul (n : N) (w : W) : Φ (iN n * w) = ρN n * Φ w := by
  refine LinearMap.congr_fun (hsurj.linearMap_ext_of_triangularMap
    (f := Φ ∘ₗ LinearMap.mulLeft R (iN n)) (g := LinearMap.mulLeft R (ρN n) ∘ₗ Φ)
    fun n' t p => ?_) w
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [← mul_assoc, ← map_mul, hΦ, hΦ, map_mul, mul_assoc]

include hsN hsurj in
/-- Let `a j ∈ W` and `b j ∈ C` be two families. To prove `Φ (a j * w) = b j * Φ w` for all `j` and
`w`, it suffices to prove it for the products `w = iT t * iP p`, and to pass from `w`, for all `j`
at once, to `iN f * w` for the generators `f` of `N`. -/
private theorem map_mul_of_generators {J : Type*} {a : J → W} {b : J → C}
    (base : ∀ j t p, Φ (a j * (iT t * iP p)) = b j * Φ (iT t * iP p))
    (step : ∀ f ∈ sN, ∀ w, (∀ j, Φ (a j * w) = b j * Φ w) →
      ∀ j, Φ (a j * (iN f * w)) = b j * Φ (iN f * w)) (j : J) (w : W) :
    Φ (a j * w) = b j * Φ w := by
  refine LinearMap.congr_fun (hsurj.linearMap_ext_of_triangularMap
    (f := Φ ∘ₗ LinearMap.mulLeft R (a j)) (g := LinearMap.mulLeft R (b j) ∘ₗ Φ)
    fun n t p => ?_) w
  let S : Submodule R N := ⨅ j, LinearMap.eqLocus
    (Φ ∘ₗ LinearMap.mulLeft R (a j) ∘ₗ LinearMap.mulRight R (iT t * iP p) ∘ₗ iN.toLinearMap)
    (LinearMap.mulLeft R (b j) ∘ₗ Φ ∘ₗ LinearMap.mulRight R (iT t * iP p) ∘ₗ iN.toLinearMap)
  have hS {n} : n ∈ S ↔ ∀ j, Φ (a j * (iN n * (iT t * iP p))) =
      b j * Φ (iN n * (iT t * iP p)) := by
    simp only [S, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply]
  have h1 : 1 ∈ S := hS.2 fun j => by simpa only [map_one, one_mul] using base j t p
  have hn : n • 1 ∈ S := S.smul_mem_of_mem_adjoin (s := sN) (fun f hf n hn => hS.2 fun j => by
    simpa only [smul_eq_mul, map_mul, mul_assoc] using step f hf _ (hS.1 hn) j)
    (hsN ▸ Algebra.mem_top) h1
  rw [smul_eq_mul, mul_one] at hn
  exact hS.1 hn j

include hΦ hsN hsurj in
private theorem map_iT_mul
    (hTN : ∀ t, ∀ f ∈ sN, ∃ t', iT t * iN f = iN f * iT t' ∧ ρT t * ρN f = ρN f * ρT t')
    (t : T) (w : W) : Φ (iT t * w) = ρT t * Φ w := by
  have hTP (t p) : Φ (iT t * iP p) = ρT t * ρP p := by simpa using hΦ 1 t p
  refine map_mul_of_generators hsN hsurj (fun t t₁ p => ?_) (fun f hf w hw t => ?_) t w
  · rw [← mul_assoc, ← map_mul, hTP, hTP, map_mul, mul_assoc]
  · obtain ⟨t', h, h'⟩ := hTN t f hf
    calc Φ (iT t * (iN f * w)) = Φ (iN f * (iT t' * w)) := by simp only [← mul_assoc, h]
      _ = ρN f * (ρT t' * Φ w) := by rw [map_iN_mul hΦ hsurj, hw]
      _ = ρT t * (ρN f * Φ w) := by simp only [← mul_assoc, h']
      _ = ρT t * Φ (iN f * w) := by rw [map_iN_mul hΦ hsurj]

include hΦ hsN hsurj in
private theorem map_iP_mul
    (hTN : ∀ t, ∀ f ∈ sN, ∃ t', iT t * iN f = iN f * iT t' ∧ ρT t * ρN f = ρN f * ρT t')
    (hPT : ∀ g ∈ sP, ∀ t, ∃ t', iP g * iT t = iT t' * iP g ∧ ρP g * ρT t = ρT t' * ρP g)
    (hPN : ∀ g ∈ sP, ∀ f ∈ sN, ∃ l : List (N × T × P), (∀ x ∈ l, x.2.2 ∈ sP) ∧
      iP g * iN f = (l.map fun x => iN x.1 * (iT x.2.1 * iP x.2.2)).sum ∧
      ρP g * ρN f = (l.map fun x => ρN x.1 * (ρT x.2.1 * ρP x.2.2)).sum)
    {g : P} (hg : g ∈ sP) (w : W) : Φ (iP g * w) = ρP g * Φ w := by
  have hTP (t p) : Φ (iT t * iP p) = ρT t * ρP p := by simpa using hΦ 1 t p
  refine map_mul_of_generators (a := fun g : sP => iP g) (b := fun g : sP => ρP g) hsN hsurj
    (fun ⟨g, hg⟩ t p => ?_) (fun f hf w hw ⟨g, hg⟩ => ?_) ⟨g, hg⟩ w
  · obtain ⟨t', h, h'⟩ := hPT g hg t
    calc Φ (iP g * (iT t * iP p)) = Φ (iT t' * iP (g * p)) := by
          simp only [map_mul, ← mul_assoc, h]
      _ = ρT t' * (ρP g * ρP p) := by rw [hTP, map_mul]
      _ = ρP g * (ρT t * ρP p) := by simp only [← mul_assoc, h']
      _ = ρP g * Φ (iT t * iP p) := by rw [hTP]
  · obtain ⟨l, hl, h, h'⟩ := hPN g hg f hf
    calc Φ (iP g * (iN f * w))
        = (l.map fun x => Φ (iN x.1 * (iT x.2.1 * (iP x.2.2 * w)))).sum := by
          rw [← mul_assoc, h]
          simp only [← List.sum_map_mul_right, map_list_sum, List.map_map, Function.comp_def,
            mul_assoc]
      _ = (l.map fun x => ρN x.1 * (ρT x.2.1 * (ρP x.2.2 * Φ w))).sum :=
          congrArg List.sum (List.map_congr_left fun x hx => by
            rw [map_iN_mul hΦ hsurj, map_iT_mul hΦ hsN hsurj hTN, hw ⟨x.2.2, hl x hx⟩])
      _ = ρP g * (ρN f * Φ w) := by
          rw [← mul_assoc, h']
          simp only [← List.sum_map_mul_right, mul_assoc]
      _ = ρP g * Φ (iN f * w) := by rw [map_iN_mul hΦ hsurj]

end Linear

end TauCeti

open TauCeti in
/-- **Homomorphisms from an algebra with a triangular decomposition.** Suppose that multiplication
`N ⊗ (T ⊗ P) → W` is bijective, that `sN`, `sT`, `sP` generate `N`, `T`, `P`, and that homomorphisms
`ρN`, `ρT`, `ρP` from `N`, `T`, `P` to `C` respect

* a rule `t f = f t'` with `t' ∈ T` for each `t ∈ sT`, `f ∈ sN`;
* a rule `g t = t' g` with `t' ∈ T` for each `g ∈ sP`, `t ∈ sT`;
* a rule `g f = ∑ n t g'` with `g' ∈ sP` for each `g ∈ sP`, `f ∈ sN`.

Then there is a unique homomorphism `W → C` that restricts to `ρN`, `ρT` and `ρP`. -/
theorem Function.Bijective.existsUnique_algHom_of_triangularMap
    (hbij : Function.Bijective (iN.triangularMap iT iP)) {sN : Set N}
    (hsN : Algebra.adjoin R sN = ⊤) {sT : Set T} (hsT : Algebra.adjoin R sT = ⊤) {sP : Set P}
    (hsP : Algebra.adjoin R sP = ⊤)
    (hTN : ∀ t ∈ sT, ∀ f ∈ sN, ∃ t', iT t * iN f = iN f * iT t' ∧ ρT t * ρN f = ρN f * ρT t')
    (hPT : ∀ g ∈ sP, ∀ t ∈ sT, ∃ t', iP g * iT t = iT t' * iP g ∧ ρP g * ρT t = ρT t' * ρP g)
    (hPN : ∀ g ∈ sP, ∀ f ∈ sN, ∃ l : List (N × T × P), (∀ x ∈ l, x.2.2 ∈ sP) ∧
      iP g * iN f = (l.map fun x => iN x.1 * (iT x.2.1 * iP x.2.2)).sum ∧
      ρP g * ρN f = (l.map fun x => ρN x.1 * (ρT x.2.1 * ρP x.2.2)).sum) :
    ∃! Φ : W →ₐ[R] C, Φ.comp iN = ρN ∧ Φ.comp iT = ρT ∧ Φ.comp iP = ρP := by
  replace hTN (t) (f) (hf : f ∈ sN) :
      ∃ t', iT t * iN f = iN f * iT t' ∧ ρT t * ρN f = ρN f * ρT t' := by
    simpa [eq_comm] using Subalgebra.exists_prodMk_mem_of_adjoin_eq_top hsT
      (S := intertwiningSubalgebra (iN f) (iT.comp (.fst R T T)) (iT.comp (.snd R T T)) ⊓
        intertwiningSubalgebra (ρN f) (ρT.comp (.fst R T T)) (ρT.comp (.snd R T T)))
      (fun t ht => by simpa [eq_comm] using hTN t ht f hf) t
  replace hPT (g) (hg : g ∈ sP) (t) :
      ∃ t', iP g * iT t = iT t' * iP g ∧ ρP g * ρT t = ρT t' * ρP g := by
    simpa using Subalgebra.exists_prodMk_mem_of_adjoin_eq_top hsT
      (S := intertwiningSubalgebra (iP g) (iT.comp (.snd R T T)) (iT.comp (.fst R T T)) ⊓
        intertwiningSubalgebra (ρP g) (ρT.comp (.snd R T T)) (ρT.comp (.fst R T T)))
      (fun t ht => by simpa using hPT g hg t ht) t
  let μ := LinearEquiv.ofBijective _ hbij
  let Φ : W →ₗ[R] C := ρN.triangularMap ρT ρP ∘ₗ μ.symm.toLinearMap
  have hΦ (n t p) : Φ (iN n * (iT t * iP p)) = ρN n * (ρT t * ρP p) := by
    have h : μ.symm (iN n * (iT t * iP p)) = n ⊗ₜ (t ⊗ₜ p) :=
      μ.symm_apply_eq.2 (AlgHom.triangularMap_tmul iN iT iP n t p).symm
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h, AlgHom.triangularMap_tmul]
  have hN (n) : Φ (iN n) = ρN n := by simpa using hΦ n 1 1
  have hT (t) : Φ (iT t) = ρT t := by simpa using hΦ 1 t 1
  have hP (p) : Φ (iP p) = ρP p := by simpa using hΦ 1 1 p
  have h1 : Φ 1 = 1 := by simpa using hN 1
  -- The elements `w` with `Φ (w * u) = Φ w * Φ u` for all `u` form a subalgebra.
  let S : Subalgebra R W :=
    { carrier := {w | ∀ u, Φ (w * u) = Φ w * Φ u}
      mul_mem' := fun {a b} ha hb u => by rw [mul_assoc, ha, hb, ha, mul_assoc]
      add_mem' := fun {a b} ha hb u => by rw [add_mul, map_add, map_add, add_mul, ha, hb]
      algebraMap_mem' := fun r u => by
        rw [← Algebra.smul_def, map_smul, Algebra.algebraMap_eq_smul_one, map_smul, h1,
          smul_one_mul] }
  have hSP : iP.range ≤ S := by
    rw [← Algebra.map_top, ← hsP, AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨g, hg, rfl⟩ u
    rw [hP, map_iP_mul hΦ hsN hbij.2 hTN hPT hPN hg]
  have hmul (w u : W) : Φ (w * u) = Φ w * Φ u := by
    refine LinearMap.congr_fun (hbij.2.linearMap_ext_of_triangularMap
      (f := Φ ∘ₗ LinearMap.mulRight R u) (g := LinearMap.mulRight R (Φ u) ∘ₗ Φ)
      fun n t p => ?_) w
    have hp : Φ (iP p * u) = ρP p * Φ u := hP p ▸ hSP ⟨p, rfl⟩ u
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc, hΦ,
      map_iN_mul hΦ hbij.2, map_iT_mul hΦ hsN hbij.2 hTN, hp]
  refine ⟨AlgHom.ofLinearMap Φ h1 hmul,
    ⟨AlgHom.ext hN, AlgHom.ext hT, AlgHom.ext hP⟩, ?_⟩
  rintro Ψ ⟨rfl, rfl, rfl⟩
  exact AlgHom.toLinearMap_injective (hbij.2.linearMap_ext_of_triangularMap fun n t p => by
    simp [hΦ])
