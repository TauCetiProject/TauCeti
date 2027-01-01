/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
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
* `Function.Bijective.triangularLift`: the homomorphism `W → C` that restricts to `ρN`, `ρT`, `ρP`.

## Main results

* `Function.Surjective.linearMap_ext_of_triangularMap`: if the multiplication map is surjective,
  semilinear maps from `W` are determined by their values on the products `iN n * (iT t * iP p)`.
* `Function.Surjective.algHom_ext_of_triangularMap`: if the multiplication map is surjective,
  homomorphisms from `W` are determined by their composites with `iN`, `iT` and `iP`.
* `Function.Bijective.existsUnique_algHom_of_triangularMap`: existence and uniqueness of the
  extension.
* `AlgHom.triangularMap_baseChange`: for a commutative `R`-algebra `A`, the multiplication map of
  the base changes of `iN`, `iT`, `iP` to `A` is the base change of the multiplication map. So it is
  surjective or bijective if the original one is (`Function.Surjective.triangularMap_baseChange`,
  `Function.Bijective.triangularMap_baseChange`).
* `Function.Surjective.triangularMap_of_comp_eq`, `Function.Bijective.triangularMap_of_ker_le_span`:
  the multiplication map of a quotient of `W`, with a quotient of `T` in place of `T`, is surjective
  if the original one is. It is bijective if the original one is and the relations of the quotient
  of `W` are elements of `T` that commute with `P`.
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

variable {iN : N →ₐ[R] W} {iT : T →ₐ[R] W} {iP : P →ₐ[R] W}

section BaseChange

variable (A : Type*) [CommSemiring A] [Algebra R A]

/-- The multiplication map of the base changes of `iN`, `iT` and `iP` to `A` is the base change of
the multiplication map of `iN`, `iT` and `iP`, up to the isomorphism of `A ⊗ (N ⊗ (T ⊗ P))` with
`(A ⊗ N) ⊗ ((A ⊗ T) ⊗ (A ⊗ P))`. -/
theorem AlgHom.triangularMap_baseChange (iN : N →ₐ[R] W) (iT : T →ₐ[R] W) (iP : P →ₐ[R] W) :
    (Algebra.TensorProduct.map (.id A A) iN).triangularMap (Algebra.TensorProduct.map (.id A A) iT)
        (Algebra.TensorProduct.map (.id A A) iP) ∘ₗ
      (AlgebraTensorModule.distribBaseChange R A N (T ⊗[R] P) ≪≫ₗ
        TensorProduct.congr (.refl A _)
          (AlgebraTensorModule.distribBaseChange R A T P)).toLinearMap =
      (iN.triangularMap iT iP).baseChange A := by
  ext n t p
  simp

/-- If the multiplication map `N ⊗ (T ⊗ P) → W` is surjective, then so is the multiplication map of
the base changes of `iN`, `iT` and `iP`. -/
theorem Function.Surjective.triangularMap_baseChange
    (h : Function.Surjective (iN.triangularMap iT iP)) :
    Function.Surjective ((Algebra.TensorProduct.map (.id A A) iN).triangularMap
      (Algebra.TensorProduct.map (.id A A) iT) (Algebra.TensorProduct.map (.id A A) iP)) := by
  have hA : Function.Surjective ((iN.triangularMap iT iP).baseChange A) :=
    LinearMap.baseChange_surjective A h
  rw [← AlgHom.triangularMap_baseChange, LinearMap.coe_comp] at hA
  exact hA.of_comp

/-- If the multiplication map `N ⊗ (T ⊗ P) → W` is bijective, then so is the multiplication map of
the base changes of `iN`, `iT` and `iP`. -/
theorem Function.Bijective.triangularMap_baseChange
    (h : Function.Bijective (iN.triangularMap iT iP)) :
    Function.Bijective ((Algebra.TensorProduct.map (.id A A) iN).triangularMap
      (Algebra.TensorProduct.map (.id A A) iT) (Algebra.TensorProduct.map (.id A A) iP)) := by
  have hA : Function.Bijective ((iN.triangularMap iT iP).baseChange A) := by
    rw [LinearMap.baseChange_eq_lTensor, LinearMap.lTensor_def]
    exact TensorProduct.map_bijective Function.bijective_id h
  rw [← AlgHom.triangularMap_baseChange, LinearMap.coe_comp] at hA
  exact (Function.Bijective.of_comp_iff _ (LinearEquiv.bijective _)).1 hA

end BaseChange

section Quotient

variable {T' W' : Type*} [Semiring T'] [Semiring W'] [Algebra R T'] [Algebra R W']

/-- Let `π : W → W'` and `q : T → T'` be homomorphisms such that `π ∘ iT` factors through `q`. The
multiplication map of `W'`, composed with `q` on the toral factor, is `π` after the multiplication
map of `W`. -/
theorem AlgHom.triangularMap_comp_lTensor_rTensor (iN : N →ₐ[R] W) (iP : P →ₐ[R] W)
    {π : W →ₐ[R] W'} {q : T →ₐ[R] T'} {jT : T' →ₐ[R] W'} (hjT : jT.comp q = π.comp iT) :
    (π.comp iN).triangularMap jT (π.comp iP) ∘ₗ
        LinearMap.lTensor N (LinearMap.rTensor P q.toLinearMap) =
      π.toLinearMap ∘ₗ iN.triangularMap iT iP :=
  TensorProduct.ext_threefold' fun n t p => by
    have ht : jT (q t) = π (iT t) := DFunLike.congr_fun hjT t
    simp [ht]

/-- If the multiplication map `N ⊗ (T ⊗ P) → W` is surjective, then so is the multiplication map
`N ⊗ (T' ⊗ P) → W'` of a quotient `W'` of `W`, for every homomorphism `T' → W'` through which
`T → W'` factors. -/
theorem Function.Surjective.triangularMap_of_comp_eq
    (h : Function.Surjective (iN.triangularMap iT iP)) {π : W →ₐ[R] W'}
    (hπ : Function.Surjective π) {q : T →ₐ[R] T'} {jT : T' →ₐ[R] W'}
    (hjT : jT.comp q = π.comp iT) :
    Function.Surjective ((π.comp iN).triangularMap jT (π.comp iP)) := by
  have hc : Function.Surjective ((π.comp iN).triangularMap jT (π.comp iP) ∘ₗ
      LinearMap.lTensor N (LinearMap.rTensor P q.toLinearMap)) := by
    rw [AlgHom.triangularMap_comp_lTensor_rTensor iN iP hjT]
    exact hπ.comp h
  rw [LinearMap.coe_comp] at hc
  exact hc.of_comp

/-- **Quotients by relations in the toral part.** Let the multiplication map `N ⊗ (T ⊗ P) → W` be
bijective, let `π : W → W'` be a surjective homomorphism whose kernel is contained in the left ideal
generated by `iT s`, for `s` in a set `S` of elements of `T`, and suppose that these `iT s` commute
with the image of `P`. If `π ∘ iT` factors through a surjective homomorphism `q : T → T'` which
vanishes on `S`, then the multiplication map `N ⊗ (T' ⊗ P) → W'` is bijective. -/
theorem Function.Bijective.triangularMap_of_ker_le_span {R N T P W T' W' : Type*}
    [CommRing R] [Ring N] [Ring T] [Ring P] [Ring W] [Ring T'] [Ring W'] [Algebra R N]
    [Algebra R T] [Algebra R P] [Algebra R W] [Algebra R T'] [Algebra R W']
    {iN : N →ₐ[R] W} {iT : T →ₐ[R] W} {iP : P →ₐ[R] W}
    (h : Function.Bijective (iN.triangularMap iT iP)) {π : W →ₐ[R] W'}
    (hπ : Function.Surjective π) {q : T →ₐ[R] T'} (hq : Function.Surjective q) {jT : T' →ₐ[R] W'}
    (hjT : jT.comp q = π.comp iT) {S : Set T} (hqS : ∀ s ∈ S, q s = 0)
    (hS : ∀ s ∈ S, ∀ p, Commute (iT s) (iP p))
    (hker : RingHom.ker (π : W →+* W') ≤ Ideal.span (iT '' S)) :
    Function.Bijective ((π.comp iN).triangularMap jT (π.comp iP)) := by
  refine ⟨?_, h.surjective.triangularMap_of_comp_eq hπ hjT⟩
  rw [injective_iff_map_eq_zero]
  set Q := LinearMap.lTensor N (LinearMap.rTensor P q.toLinearMap)
  have hQ : Function.Surjective Q :=
    LinearMap.lTensor_surjective _ (LinearMap.rTensor_surjective _ hq)
  have hcomp := AlgHom.triangularMap_comp_lTensor_rTensor iN iP hjT
  -- The left ideal generated by the `iT s` comes from the kernel of `Q`.
  have hspan {w : W} (hw : w ∈ Ideal.span (iT '' S)) :
      w ∈ (LinearMap.ker Q).map (iN.triangularMap iT iP) := by
    induction hw using Submodule.closure_induction with
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul_mem c x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨u, rfl⟩ := h.surjective c
      refine ⟨LinearMap.lTensor N (LinearMap.rTensor P (LinearMap.mulRight R s)) u, ?_, ?_⟩
      · have h0 : q.toLinearMap ∘ₗ LinearMap.mulRight R s = 0 :=
          LinearMap.ext fun t => by simp [hqS s hs]
        rw [SetLike.mem_coe, LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
          ← LinearMap.rTensor_comp, h0, LinearMap.rTensor_zero, LinearMap.lTensor_zero,
          LinearMap.zero_apply]
      · have hm : iN.triangularMap iT iP ∘ₗ
            LinearMap.lTensor N (LinearMap.rTensor P (LinearMap.mulRight R s)) =
              LinearMap.mulRight R (iT s) ∘ₗ iN.triangularMap iT iP :=
          TensorProduct.ext_threefold' fun n t p => by simp [mul_assoc, (hS s hs p).eq]
        simpa using LinearMap.congr_fun hm u
  intro z hz
  obtain ⟨w, rfl⟩ := hQ z
  have hw : π (iN.triangularMap iT iP w) = 0 := (LinearMap.congr_fun hcomp w).symm.trans hz
  obtain ⟨w', hw', he⟩ := hspan (hker (RingHom.mem_ker.2 hw))
  rwa [h.injective he] at hw'

end Quotient

/-- If the multiplication map `N ⊗ (T ⊗ P) → W` is surjective, then two semilinear maps from `W`
that agree on the products `iN n * (iT t * iP p)` are equal. -/
theorem Function.Surjective.linearMap_ext_of_triangularMap {S M : Type*} [CommSemiring S]
    {σ : R →+* S} [AddCommMonoid M] [Module S M]
    (hsurj : Function.Surjective (iN.triangularMap iT iP)) {f g : W →ₛₗ[σ] M}
    (h : ∀ n t p, f (iN n * (iT t * iP p)) = g (iN n * (iT t * iP p))) : f = g :=
  (LinearMap.cancel_right hsurj).1 <| TensorProduct.ext_threefold' fun n t p => by
    simpa using h n t p

/-- If the multiplication map `N ⊗ (T ⊗ P) → W` is surjective, then two homomorphisms from `W` that
have the same composites with `iN`, `iT` and `iP` are equal. -/
theorem Function.Surjective.algHom_ext_of_triangularMap
    (hsurj : Function.Surjective (iN.triangularMap iT iP)) {Φ Ψ : W →ₐ[R] C}
    (hN : Φ.comp iN = Ψ.comp iN) (hT : Φ.comp iT = Ψ.comp iT) (hP : Φ.comp iP = Ψ.comp iP) :
    Φ = Ψ := by
  refine AlgHom.toLinearMap_injective (hsurj.linearMap_ext_of_triangularMap fun n t p => ?_)
  have hn : Φ (iN n) = Ψ (iN n) := DFunLike.congr_fun hN n
  have ht : Φ (iT t) = Ψ (iT t) := DFunLike.congr_fun hT t
  have hp : Φ (iP p) = Ψ (iP p) := DFunLike.congr_fun hP p
  simp only [AlgHom.toLinearMap_apply, map_mul, hn, ht, hp]

namespace TauCeti

section Linear

variable {ρN : N →ₐ[R] C} {ρT : T →ₐ[R] C} {ρP : P →ₐ[R] C}
  {Φ : W →ₗ[R] C} (hΦ : ∀ n t p, Φ (iN n * (iT t * iP p)) = ρN n * (ρT t * ρP p))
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

section Lift

variable (hbij : Function.Bijective (iN.triangularMap iT iP)) (ρN : N →ₐ[R] C) (ρT : T →ₐ[R] C)
  (ρP : P →ₐ[R] C)

/-- The linear map `iN n * (iT t * iP p) ↦ ρN n * (ρT t * ρP p)`. -/
private noncomputable def triangularLiftLinear : W →ₗ[R] C :=
  ρN.triangularMap ρT ρP ∘ₗ (LinearEquiv.ofBijective _ hbij).symm.toLinearMap

private theorem triangularLiftLinear_apply (n : N) (t : T) (p : P) :
    triangularLiftLinear hbij ρN ρT ρP (iN n * (iT t * iP p)) = ρN n * (ρT t * ρP p) := by
  have h : (LinearEquiv.ofBijective _ hbij).symm (iN n * (iT t * iP p)) = n ⊗ₜ (t ⊗ₜ p) :=
    (LinearEquiv.symm_apply_eq _).2 (AlgHom.triangularMap_tmul iN iT iP n t p).symm
  rw [triangularLiftLinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h,
    AlgHom.triangularMap_tmul]

variable {sN : Set N} (hsN : Algebra.adjoin R sN = ⊤) {sT : Set T}
  (hsT : Algebra.adjoin R sT = ⊤) {sP : Set P} (hsP : Algebra.adjoin R sP = ⊤)
  (hTN : ∀ t ∈ sT, ∀ f ∈ sN, ∃ t', iT t * iN f = iN f * iT t' ∧ ρT t * ρN f = ρN f * ρT t')
  (hPT : ∀ g ∈ sP, ∀ t ∈ sT, ∃ t', iP g * iT t = iT t' * iP g ∧ ρP g * ρT t = ρT t' * ρP g)
  (hPN : ∀ g ∈ sP, ∀ f ∈ sN, ∃ l : List (N × T × P), (∀ x ∈ l, x.2.2 ∈ sP) ∧
    iP g * iN f = (l.map fun x => iN x.1 * (iT x.2.1 * iP x.2.2)).sum ∧
    ρP g * ρN f = (l.map fun x => ρN x.1 * (ρT x.2.1 * ρP x.2.2)).sum)

include hsN hsT hsP hTN hPT hPN in
private theorem triangularLiftLinear_mul (w u : W) :
    triangularLiftLinear hbij ρN ρT ρP (w * u) =
      triangularLiftLinear hbij ρN ρT ρP w * triangularLiftLinear hbij ρN ρT ρP u := by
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
  let Φ := triangularLiftLinear hbij ρN ρT ρP
  have hΦ (n t p) : Φ (iN n * (iT t * iP p)) = ρN n * (ρT t * ρP p) :=
    triangularLiftLinear_apply hbij ρN ρT ρP n t p
  -- The graph of `Φ` is stable under multiplication by `(iP g, ρP g)` for `g ∈ sP`, hence for every
  -- `g ∈ P`.
  have hp (p) (u : W) : Φ (iP p * u) = ρP p * Φ u := by
    have h : (iP.prod ρP p) • (u, Φ u) ∈ Φ.graph :=
      Φ.graph.smul_mem_of_mem_adjoin (s := iP.prod ρP '' sP) (by
        rintro _ ⟨g, hg, rfl⟩ x hx
        rw [LinearMap.mem_graph_iff] at hx ⊢
        simpa [hx] using (map_iP_mul hΦ hsN hbij.2 hTN hPT hPN hg x.1).symm)
        (Algebra.adjoin_image_eq_range (iP.prod ρP) hsP ▸ ⟨p, rfl⟩) ((Φ.mem_graph_iff _).2 rfl)
    simpa [eq_comm] using h
  refine LinearMap.congr_fun (hbij.2.linearMap_ext_of_triangularMap
    (f := Φ ∘ₗ LinearMap.mulRight R u) (g := LinearMap.mulRight R (Φ u) ∘ₗ Φ) fun n t p => ?_) w
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc, hΦ,
    map_iN_mul hΦ hbij.2, map_iT_mul hΦ hsN hbij.2 hTN, hp]

/-- **Homomorphisms from an algebra with a triangular decomposition.** Suppose that multiplication
`N ⊗ (T ⊗ P) → W` is bijective, that `sN`, `sT`, `sP` generate `N`, `T`, `P`, and that homomorphisms
`ρN`, `ρT`, `ρP` from `N`, `T`, `P` to `C` respect

* a rule `t f = f t'` with `t' ∈ T` for each `t ∈ sT`, `f ∈ sN`;
* a rule `g t = t' g` with `t' ∈ T` for each `g ∈ sP`, `t ∈ sT`;
* a rule `g f = ∑ n t g'` with `g' ∈ sP` for each `g ∈ sP`, `f ∈ sN`.

This is the homomorphism `W → C` that restricts to `ρN`, `ρT` and `ρP`. By
`Function.Surjective.algHom_ext_of_triangularMap` it is the only one. -/
noncomputable def _root_.Function.Bijective.triangularLift : W →ₐ[R] C :=
  AlgHom.ofLinearMap (triangularLiftLinear hbij ρN ρT ρP)
    (by simpa using triangularLiftLinear_apply hbij ρN ρT ρP 1 1 1)
    (triangularLiftLinear_mul hbij ρN ρT ρP hsN hsT hsP hTN hPT hPN)

@[simp]
theorem _root_.Function.Bijective.triangularLift_comp_iN :
    (hbij.triangularLift ρN ρT ρP hsN hsT hsP hTN hPT hPN).comp iN = ρN := by
  ext n
  simpa [Function.Bijective.triangularLift] using
    triangularLiftLinear_apply hbij ρN ρT ρP n 1 1

@[simp]
theorem _root_.Function.Bijective.triangularLift_comp_iT :
    (hbij.triangularLift ρN ρT ρP hsN hsT hsP hTN hPT hPN).comp iT = ρT := by
  ext t
  simpa [Function.Bijective.triangularLift] using
    triangularLiftLinear_apply hbij ρN ρT ρP 1 t 1

@[simp]
theorem _root_.Function.Bijective.triangularLift_comp_iP :
    (hbij.triangularLift ρN ρT ρP hsN hsT hsP hTN hPT hPN).comp iP = ρP := by
  ext p
  simpa [Function.Bijective.triangularLift] using
    triangularLiftLinear_apply hbij ρN ρT ρP 1 1 p

@[simp]
theorem _root_.Function.Bijective.triangularLift_apply_iN (n : N) :
    hbij.triangularLift ρN ρT ρP hsN hsT hsP hTN hPT hPN (iN n) = ρN n :=
  DFunLike.congr_fun (hbij.triangularLift_comp_iN ρN ρT ρP hsN hsT hsP hTN hPT hPN) n

@[simp]
theorem _root_.Function.Bijective.triangularLift_apply_iT (t : T) :
    hbij.triangularLift ρN ρT ρP hsN hsT hsP hTN hPT hPN (iT t) = ρT t :=
  DFunLike.congr_fun (hbij.triangularLift_comp_iT ρN ρT ρP hsN hsT hsP hTN hPT hPN) t

@[simp]
theorem _root_.Function.Bijective.triangularLift_apply_iP (p : P) :
    hbij.triangularLift ρN ρT ρP hsN hsT hsP hTN hPT hPN (iP p) = ρP p :=
  DFunLike.congr_fun (hbij.triangularLift_comp_iP ρN ρT ρP hsN hsT hsP hTN hPT hPN) p

variable {ρN ρT ρP} in
include hbij hsN hsT hsP hTN hPT hPN in
/-- Under the hypotheses of `Function.Bijective.triangularLift` there is a unique homomorphism
`W → C` that restricts to `ρN`, `ρT` and `ρP`. -/
theorem _root_.Function.Bijective.existsUnique_algHom_of_triangularMap :
    ∃! Φ : W →ₐ[R] C, Φ.comp iN = ρN ∧ Φ.comp iT = ρT ∧ Φ.comp iP = ρP :=
  ⟨hbij.triangularLift ρN ρT ρP hsN hsT hsP hTN hPT hPN, by simp, fun _ ⟨hN, hT, hP⟩ =>
    hbij.2.algHom_ext_of_triangularMap (by simp [hN]) (by simp [hT]) (by simp [hP])⟩

end Lift

end TauCeti
