/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Homomorphisms from an algebra with a triangular decomposition

Let `W` be an algebra with homomorphisms `iN`, `iT`, `iP` from algebras `N`, `T`, `P`, such that
multiplication `n ⊗ t ⊗ p ↦ iN n * iT t * iP p` is a bijection `N ⊗ T ⊗ P → W`. Enveloping algebras
of semisimple Lie algebras and their quantized versions are of this form, with `N` and `P` the
negative and positive halves and `T` the toral part.

This file shows that homomorphisms `ρN`, `ρT`, `ρP` from the three parts to an algebra `C` come from
a unique homomorphism `W → C`, if they respect the rules for moving generators of `T` past
generators of `N`, generators of `P` past generators of `T`, and generators of `P` past generators
of `N`. The relations inside `N`, `T` and `P` need not be known.

## Main definitions

* `TauCeti.triangularMap`: the multiplication map `N ⊗ (T ⊗ P) → W`.

## Main results

* `TauCeti.existsUnique_algHom_of_bijective_triangularMap`: the extension theorem.
-/

public section

open TensorProduct

namespace TauCeti

variable {R N T P W C : Type*} [CommSemiring R] [Semiring N] [Semiring T] [Semiring P] [Semiring W]
  [Semiring C] [Algebra R N] [Algebra R T] [Algebra R P] [Algebra R W] [Algebra R C]

/-- The multiplication map `n ⊗ (t ⊗ p) ↦ iN n * (iT t * iP p)`. -/
noncomputable def triangularMap (iN : N →ₐ[R] W) (iT : T →ₐ[R] W) (iP : P →ₐ[R] W) :
    N ⊗[R] (T ⊗[R] P) →ₗ[R] W :=
  LinearMap.mul' R W ∘ₗ TensorProduct.map iN.toLinearMap
    (LinearMap.mul' R W ∘ₗ TensorProduct.map iT.toLinearMap iP.toLinearMap)

@[simp]
theorem triangularMap_tmul (iN : N →ₐ[R] W) (iT : T →ₐ[R] W) (iP : P →ₐ[R] W) (n : N) (t : T)
    (p : P) : triangularMap iN iT iP (n ⊗ₜ (t ⊗ₜ p)) = iN n * (iT t * iP p) := by
  simp [triangularMap]

variable {iN : N →ₐ[R] W} {iT : T →ₐ[R] W} {iP : P →ₐ[R] W} {ρN : N →ₐ[R] C} {ρT : T →ₐ[R] C}
  {ρP : P →ₐ[R] C}

/-- To check that a submodule of `N` contains everything, check `1` and left multiplication by
generators. -/
private theorem mem_of_adjoin_eq_top {s : Set N} (hs : Algebra.adjoin R s = ⊤) (S : Submodule R N)
    (h1 : 1 ∈ S) (hmul : ∀ f ∈ s, ∀ n ∈ S, f * n ∈ S) (n : N) : n ∈ S := by
  have hn : n ∈ Subalgebra.toSubmodule (Algebra.adjoin R s) := by simp [hs]
  rw [Algebra.adjoin_eq_span] at hn
  refine Submodule.span_le.2 (fun m hm => ?_) hn
  induction hm using Submonoid.closure_induction_left with
  | one => exact h1
  | mul_left f hf m _ ih => exact hmul f hf m ih

/-- The pairs `(t, t')` with `t w = w t'` form a subalgebra. -/
private def exchange {A : Type*} [Semiring A] [Algebra R A] (φ : T →ₐ[R] A) (w : A) :
    Subalgebra R (T × T) where
  carrier := {p | φ p.1 * w = w * φ p.2}
  mul_mem' {a b} (ha : _ = _) (hb : _ = _) := by
    change φ (a.1 * b.1) * w = w * φ (a.2 * b.2)
    rw [map_mul, map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  add_mem' {a b} (ha : _ = _) (hb : _ = _) := by
    change φ (a.1 + b.1) * w = w * φ (a.2 + b.2)
    rw [map_add, map_add, add_mul, mul_add, ha, hb]
  algebraMap_mem' r := by
    change φ (algebraMap R T r) * w = w * φ (algebraMap R T r)
    rw [AlgHom.commutes, Algebra.commutes]

/-- If each generator `t` has a partner `t'` with `(t, t')` in a subalgebra, then so does every
element. -/
private theorem exists_mem_of_adjoin_eq_top {s : Set T} (hs : Algebra.adjoin R s = ⊤)
    {S : Subalgebra R (T × T)} (h : ∀ t ∈ s, ∃ t', (t, t') ∈ S) (t : T) : ∃ t', (t, t') ∈ S := by
  have h1 : S.map (AlgHom.fst R T T) = ⊤ := by
    refine top_le_iff.1 (hs ▸ Algebra.adjoin_le fun t ht => ?_)
    obtain ⟨t', h'⟩ := h t ht
    exact ⟨(t, t'), h', rfl⟩
  obtain ⟨⟨_, t'⟩, h', rfl⟩ := h1 ▸ Algebra.mem_top (R := R) (x := t)
  exact ⟨t', h'⟩

section Linear

variable {Φ : W →ₗ[R] C} (hΦ : ∀ n t p, Φ (iN n * (iT t * iP p)) = ρN n * (ρT t * ρP p))
  {sN : Set N} (hsN : Algebra.adjoin R sN = ⊤) {sP : Set P}
  (hsurj : Function.Surjective (triangularMap iN iT iP))

include hsurj in
/-- To check a linear identity on `W`, check it on the products. -/
private theorem induction_triangular {f g : W →ₗ[R] C}
    (h : ∀ n t p, f (iN n * (iT t * iP p)) = g (iN n * (iT t * iP p))) (w : W) : f w = g w := by
  obtain ⟨z, rfl⟩ := hsurj w
  have h' : f ∘ₗ triangularMap iN iT iP = g ∘ₗ triangularMap iN iT iP := by
    ext n t p
    simpa using h n t p
  exact LinearMap.congr_fun h' z

include hΦ hsurj in
private theorem map_iN_mul (n : N) (w : W) : Φ (iN n * w) = ρN n * Φ w := by
  refine induction_triangular hsurj (f := Φ ∘ₗ LinearMap.mulLeft R (iN n))
    (g := LinearMap.mulLeft R (ρN n) ∘ₗ Φ) (fun n' t p => ?_) w
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [← mul_assoc, ← map_mul, hΦ, hΦ, map_mul, mul_assoc]

include hΦ hsN hsurj in
private theorem map_iT_mul
    (hTN : ∀ t, ∀ f ∈ sN, ∃ t', iT t * iN f = iN f * iT t' ∧ ρT t * ρN f = ρN f * ρT t')
    (t : T) (w : W) : Φ (iT t * w) = ρT t * Φ w := by
  refine induction_triangular hsurj (f := Φ ∘ₗ LinearMap.mulLeft R (iT t))
    (g := LinearMap.mulLeft R (ρT t) ∘ₗ Φ) (fun n t₁ p => ?_) w
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, hΦ]
  let S : Submodule R N :=
    { carrier := {n | ∀ t, Φ (iT t * (iN n * (iT t₁ * iP p))) = ρT t * (ρN n * (ρT t₁ * ρP p))}
      add_mem' := fun ha hb t => by simp only [map_add, add_mul, mul_add, ha t, hb t]
      zero_mem' := fun t => by simp
      smul_mem' := fun r a ha t => by
        simp only [map_smul, smul_mul_assoc, mul_smul_comm, ha t] }
  refine mem_of_adjoin_eq_top hsN S (fun t => ?_) (fun f hf n hn t => ?_) n t
  · have h := hΦ 1 (t * t₁) p
    simpa only [map_one, one_mul, map_mul, mul_assoc] using h
  · obtain ⟨t', h, h'⟩ := hTN t f hf
    rw [map_mul iN, map_mul ρN, mul_assoc (iN f), ← mul_assoc (iT t), h, mul_assoc,
      map_iN_mul hΦ hsurj, hn t', mul_assoc (ρN f), ← mul_assoc (ρT t), h', mul_assoc]

include hΦ hsN hsurj in
private theorem map_iP_mul
    (hTN : ∀ t, ∀ f ∈ sN, ∃ t', iT t * iN f = iN f * iT t' ∧ ρT t * ρN f = ρN f * ρT t')
    (hPT : ∀ g ∈ sP, ∀ t, ∃ t', iP g * iT t = iT t' * iP g ∧ ρP g * ρT t = ρT t' * ρP g)
    (hPN : ∀ g ∈ sP, ∀ f ∈ sN, ∃ l : List (N × T × P), (∀ x ∈ l, x.2.2 ∈ sP) ∧
      iP g * iN f = (l.map fun x => iN x.1 * (iT x.2.1 * iP x.2.2)).sum ∧
      ρP g * ρN f = (l.map fun x => ρN x.1 * (ρT x.2.1 * ρP x.2.2)).sum)
    {g : P} (hg : g ∈ sP) (w : W) : Φ (iP g * w) = ρP g * Φ w := by
  refine induction_triangular hsurj (f := Φ ∘ₗ LinearMap.mulLeft R (iP g))
    (g := LinearMap.mulLeft R (ρP g) ∘ₗ Φ) (fun n t₁ p => ?_) w
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, hΦ]
  let S : Submodule R N :=
    { carrier := {n | ∀ g ∈ sP,
        Φ (iP g * (iN n * (iT t₁ * iP p))) = ρP g * (ρN n * (ρT t₁ * ρP p))}
      add_mem' := fun ha hb g hg => by simp only [map_add, add_mul, mul_add, ha g hg, hb g hg]
      zero_mem' := fun g _ => by simp
      smul_mem' := fun r a ha g hg => by
        simp only [map_smul, smul_mul_assoc, mul_smul_comm, ha g hg] }
  refine mem_of_adjoin_eq_top hsN S (fun g hg => ?_) (fun f hf n hn g hg => ?_) n g hg
  · obtain ⟨t', h, h'⟩ := hPT g hg t₁
    have h1 := hΦ 1 t' (g * p)
    simp only [map_one, one_mul, map_mul] at h1 ⊢
    rw [← mul_assoc (iP g), h, mul_assoc, h1, ← mul_assoc (ρP g), h', mul_assoc]
  · obtain ⟨l, hl, h, h'⟩ := hPN g hg f hf
    rw [map_mul iN, map_mul ρN, mul_assoc (iN f), ← mul_assoc (iP g), h, mul_assoc (ρN f),
      ← mul_assoc (ρP g), h', ← List.sum_map_mul_right, ← List.sum_map_mul_right, map_list_sum,
      List.map_map]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    simp only [Function.comp_apply, mul_assoc]
    rw [map_iN_mul hΦ hsurj, map_iT_mul hΦ hsN hsurj hTN, hn _ (hl x hx)]

end Linear

/-- **Homomorphisms from an algebra with a triangular decomposition.** Suppose that multiplication
`N ⊗ (T ⊗ P) → W` is bijective, that `sN`, `sT`, `sP` generate `N`, `T`, `P`, and that homomorphisms
`ρN`, `ρT`, `ρP` from `N`, `T`, `P` to `C` respect

* a rule `t f = f t'` with `t' ∈ T` for each `t ∈ sT`, `f ∈ sN`;
* a rule `g t = t' g` with `t' ∈ T` for each `g ∈ sP`, `t ∈ sT`;
* a rule `g f = ∑ n t g'` with `g' ∈ sP` for each `g ∈ sP`, `f ∈ sN`.

Then there is a unique homomorphism `W → C` that restricts to `ρN`, `ρT` and `ρP`. -/
theorem existsUnique_algHom_of_bijective_triangularMap
    (hbij : Function.Bijective (triangularMap iN iT iP)) {sN : Set N}
    (hsN : Algebra.adjoin R sN = ⊤) {sT : Set T} (hsT : Algebra.adjoin R sT = ⊤) {sP : Set P}
    (hsP : Algebra.adjoin R sP = ⊤)
    (hTN : ∀ t ∈ sT, ∀ f ∈ sN, ∃ t', iT t * iN f = iN f * iT t' ∧ ρT t * ρN f = ρN f * ρT t')
    (hPT : ∀ g ∈ sP, ∀ t ∈ sT, ∃ t', iP g * iT t = iT t' * iP g ∧ ρP g * ρT t = ρT t' * ρP g)
    (hPN : ∀ g ∈ sP, ∀ f ∈ sN, ∃ l : List (N × T × P), (∀ x ∈ l, x.2.2 ∈ sP) ∧
      iP g * iN f = (l.map fun x => iN x.1 * (iT x.2.1 * iP x.2.2)).sum ∧
      ρP g * ρN f = (l.map fun x => ρN x.1 * (ρT x.2.1 * ρP x.2.2)).sum) :
    ∃! Φ : W →ₐ[R] C, Φ.comp iN = ρN ∧ Φ.comp iT = ρT ∧ Φ.comp iP = ρP := by
  replace hTN (t) (f) (hf : f ∈ sN) := exists_mem_of_adjoin_eq_top hsT
    (S := exchange iT (iN f) ⊓ exchange ρT (ρN f)) (fun t ht => hTN t ht f hf) t
  replace hPT (g) (hg : g ∈ sP) (t) :
      ∃ t', iP g * iT t = iT t' * iP g ∧ ρP g * ρT t = ρT t' * ρP g :=
    exists_mem_of_adjoin_eq_top hsT (S := (exchange iT (iP g) ⊓ exchange ρT (ρP g)).comap
      ((AlgHom.snd R T T).prod (AlgHom.fst R T T))) (fun t ht => by
        obtain ⟨t', h, h'⟩ := hPT g hg t ht
        exact ⟨t', h.symm, h'.symm⟩) t |>.imp fun _ h => ⟨h.1.symm, h.2.symm⟩
  let μ := LinearEquiv.ofBijective _ hbij
  let Φ : W →ₗ[R] C := triangularMap ρN ρT ρP ∘ₗ μ.symm.toLinearMap
  have hΦ (n t p) : Φ (iN n * (iT t * iP p)) = ρN n * (ρT t * ρP p) := by
    have h : μ.symm (iN n * (iT t * iP p)) = n ⊗ₜ (t ⊗ₜ p) :=
      μ.symm_apply_eq.2 (triangularMap_tmul iN iT iP n t p).symm
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h, triangularMap_tmul]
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
  have hS (w : W) : w ∈ S := by
    obtain ⟨z, rfl⟩ := hbij.2 w
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul n z =>
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [tmul_add, map_add]; exact add_mem hx hy
      | tmul t p =>
        rw [triangularMap_tmul]
        exact mul_mem (fun u => by rw [hN, map_iN_mul hΦ hbij.2])
          (mul_mem (fun u => by rw [hT, map_iT_mul hΦ hsN hbij.2 hTN]) (hSP ⟨p, rfl⟩))
  refine ⟨AlgHom.ofLinearMap Φ h1 fun a b => hS a b,
    ⟨AlgHom.ext hN, AlgHom.ext hT, AlgHom.ext hP⟩, ?_⟩
  rintro Ψ ⟨rfl, rfl, rfl⟩
  ext w
  refine induction_triangular hbij.2 (f := Ψ.toLinearMap) (g := Φ) (fun n t p => ?_) w
  rw [hΦ]
  simp

end TauCeti
