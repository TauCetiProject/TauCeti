/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.Defs

/-!
# Witt vectors of a ring isomorphism

A ring isomorphism `e : R ≃+* S` induces a ring isomorphism `WittVector p R ≃+* WittVector p S`,
acting on Witt coordinates by `e`, with inverse induced by `e.symm`. It upgrades Mathlib's
`WittVector.map` to ring isomorphisms. Alongside Mathlib's `WittVector.map_id`, it records that
`WittVector.map` respects composition and commutes with the ghost components, and that every Witt
vector is a specialisation of the universal Witt vector over `ℤ[X₀, X₁, …]`.

## Main definitions

* `WittVector.mapEquiv`: the ring isomorphism of Witt vectors induced by a ring isomorphism.
* `WittVector.mapAlgebra`: for an `R`-algebra `S`, the action of `WittVector p R` on
  `WittVector p S` through `WittVector.map`; not a global instance. It is compatible with towers
  (`WittVector.isScalarTower_mapAlgebra`).
* `WittVector.constantCoeffAlgebra`: the action of `WittVector p R` on `R` through the zeroth Witt
  coordinate; not a global instance.
* `RingHom.wittVectorMapAlgHom`, `RingHom.wittVectorMapAlgHom_apply`: promote `WittVector.map f`
  to an `R`-algebra homomorphism when it commutes with the `R`-algebra structure maps.

## Main results

* `WittVector.map_comp`: `W(g ∘ f) = W(g) ∘ W(f)`.
* `WittVector.map_mem_span_p_pow_iff`: over a perfect ring with `p = 0`, `W(f) x` is divisible by
  `p ^ n` exactly when `f` kills the first `n` coordinates of `x`.
* `WittVector.map_map_algebraMap`: an `R`-algebra map `S → T` carries the Witt vectors coming
  from `R` over `S` to the same Witt vectors over `T`.
* `WittVector.map_map_subtype_eq`: an endomorphism of `R` fixing a subring `T` pointwise fixes the
  Witt vectors coming from `T`.
* `WittVector.ghostComponent_map`: `W(f)` commutes with the ghost components.
* `WittVector.map_eval₂Hom_mk_X`: the universal Witt vector `(X₀, X₁, …)` over `ℤ[X₀, X₁, …]`
  specialises to every Witt vector `x` under the coefficient map `Xₙ ↦ xₙ`.
* `WittVector.toRingHom_mapEquiv`: the underlying ring homomorphism of `mapEquiv e` is `map e`.
-/

public section

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

/-- `WittVector.map` respects composition: `W(g ∘ f) = W(g) ∘ W(f)`. -/
theorem map_comp {T : Type*} [CommRing T] (f : R →+* S) (g : S →+* T) :
    map (p := p) (g.comp f) = (map g).comp (map f) :=
  RingHom.ext fun _ ↦ ext fun _ ↦ by simp only [map_coeff, RingHom.comp_apply]

/-- For a ring map `f : R → S` to a perfect ring with `p = 0`, the image `W(f) x` of a Witt vector
is divisible by `p ^ n` exactly when `f` kills the first `n` coordinates of `x`. -/
theorem map_mem_span_p_pow_iff [PerfectRing S p] (hS : (p : S) = 0) (f : R →+* S)
    (x : WittVector p R) (n : ℕ) :
    map f x ∈ Ideal.span {(p ^ n : WittVector p S)} ↔ ∀ i < n, x.coeff i ∈ RingHom.ker f := by
  rcases subsingleton_or_nontrivial S with hs | hs
  · simp [RingHom.mem_ker, Subsingleton.elim (map f x) 0, Subsingleton.elim _ (0 : S)]
  · have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hS
    simp [mem_span_p_pow_iff_le_coeff_eq_zero, map_coeff, RingHom.mem_ker]

/-- An `R`-algebra map `S → T` sends the Witt vectors coming from `R` over `S` to the same Witt
vectors over `T`; in particular an `R`-algebra automorphism of `S` fixes them. -/
@[simp]
theorem map_map_algebraMap {T F : Type*} [CommRing T] [Algebra R S] [Algebra R T]
    [FunLike F S T] [AlgHomClass F R S T] (σ : F) (a : WittVector p R) :
    map (σ : S →+* T) (map (algebraMap R S) a) = map (algebraMap R T) a := by
  ext n
  simp [AlgHomClass.commutes]

variable (p R S) in
/-- For an `R`-algebra `S`, the action of `W(R)` on `W(S)` through `W(R) → W(S)`. This is not an
instance, since for `S = R` it is not the action of `W(R)` on itself by definition. -/
@[expose, instance_reducible]
noncomputable def mapAlgebra [Algebra R S] : Algebra (WittVector p R) (WittVector p S) :=
  (map (algebraMap R S)).toAlgebra

/-- The structure map of `mapAlgebra p R S` is the map of Witt vectors induced by `R → S`. -/
theorem algebraMap_mapAlgebra [Algebra R S] :
    letI := mapAlgebra p R S
    algebraMap (WittVector p R) (WittVector p S) = map (algebraMap R S) :=
  (rfl)

/-- For a tower of rings `R → S → T`, the actions `mapAlgebra` of `W(R)` and `W(S)` on `W(T)` and of
`W(R)` on `W(S)` form a tower. -/
theorem isScalarTower_mapAlgebra {T : Type*} [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] :
    letI := mapAlgebra p R S
    letI := mapAlgebra p S T
    letI := mapAlgebra p R T
    IsScalarTower (WittVector p R) (WittVector p S) (WittVector p T) :=
  letI := mapAlgebra p R S
  letI := mapAlgebra p S T
  letI := mapAlgebra p R T
  .of_algebraMap_eq fun r ↦ by
    simp only [algebraMap_mapAlgebra]
    exact (map_map_algebraMap (IsScalarTower.toAlgHom R S T) r).symm

variable (p R) in
/-- The action of `W(R)` on `R` through the zeroth Witt coordinate. This is not an instance, since
`R` may already be an algebra over `W(R)`. -/
@[expose, instance_reducible]
noncomputable def constantCoeffAlgebra : Algebra (WittVector p R) R :=
  (constantCoeff : WittVector p R →+* R).toAlgebra

/-- The structure map of `constantCoeffAlgebra p R` is the zeroth Witt coordinate. -/
theorem algebraMap_constantCoeffAlgebra :
    letI := constantCoeffAlgebra p R
    algebraMap (WittVector p R) R = constantCoeff :=
  (rfl)

/-- If a ring endomorphism `g` of `R` fixes a subring `T` pointwise, then `WittVector.map g` fixes
the Witt vectors coming from `T`. -/
theorem map_map_subtype_eq (T : Subring R) (g : R →+* R) (h : ∀ x : T, g x = x)
    (a : WittVector p T) : map g (map T.subtype a) = map T.subtype a := by
  rw [← RingHom.comp_apply, ← map_comp, show g.comp T.subtype = T.subtype from RingHom.ext h]

/-- `WittVector.map` commutes with the ghost components: `w_n(W(f) x) = f (w_n(x))`. -/
@[simp]
theorem ghostComponent_map (f : R →+* S) (n : ℕ) (x : WittVector p R) :
    ghostComponent n (map f x) = f (ghostComponent n x) := by
  simp only [ghostComponent_apply, funext (map_coeff f x)]
  simpa only [RingHom.toIntAlgHom_apply] using
    (MvPolynomial.comp_aeval_apply x.coeff f.toIntAlgHom (wittPolynomial p ℤ n)).symm

/-- The universal Witt vector `(X₀, X₁, …)` over `ℤ[X₀, X₁, …]` specialises to every Witt vector
`x` under the coefficient map `Xₙ ↦ xₙ`. -/
theorem map_eval₂Hom_mk_X (x : WittVector p R) :
    map (MvPolynomial.eval₂Hom (Int.castRingHom R) x.coeff)
      (mk p (MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ)) = x :=
  ext fun n ↦ by simp

/-- The ring isomorphism `WittVector p R ≃+* WittVector p S` induced by a ring isomorphism
`e : R ≃+* S`, acting on Witt coordinates by `e`. -/
noncomputable def mapEquiv (e : R ≃+* S) : WittVector p R ≃+* WittVector p S where
  __ := map (e : R →+* S)
  invFun := map (e.symm : S →+* R)
  left_inv x := ext fun n ↦ by simp [map_coeff]
  right_inv y := ext fun n ↦ by simp [map_coeff]

@[simp]
theorem mapEquiv_apply (e : R ≃+* S) (x : WittVector p R) :
    mapEquiv e x = map (e : R →+* S) x :=
  (rfl)

@[simp]
theorem toRingHom_mapEquiv (e : R ≃+* S) :
    (mapEquiv (p := p) e : WittVector p R →+* WittVector p S) = map (e : R →+* S) :=
  RingHom.ext fun _ ↦ mapEquiv_apply e _

@[simp]
theorem mapEquiv_symm (e : R ≃+* S) : (mapEquiv e).symm = mapEquiv (p := p) e.symm :=
  (rfl)

theorem coeff_mapEquiv (e : R ≃+* S) (x : WittVector p R) (n : ℕ) :
    (mapEquiv e x).coeff n = e (x.coeff n) :=
  map_coeff _ x n

end WittVector

namespace RingHom

/-- The functorial Witt-vector map `WittVector p K →+* WittVector p L` promoted to an `R`-algebra
homomorphism when it commutes with the `R`-algebra structure maps. -/
noncomputable def wittVectorMapAlgHom {p : ℕ} [Fact p.Prime] {R K L : Type*} [CommRing R]
    [CommRing K] [CommRing L] [Algebra R (WittVector p K)] [Algebra R (WittVector p L)]
    (f : K →+* L)
    (hf : ∀ r : R, WittVector.map f (algebraMap R (WittVector p K) r) =
      algebraMap R (WittVector p L) r) :
    WittVector p K →ₐ[R] WittVector p L where
  toRingHom := WittVector.map f
  commutes' := hf

/-- Applying `RingHom.wittVectorMapAlgHom` agrees with `WittVector.map`. -/
@[simp]
theorem wittVectorMapAlgHom_apply {p : ℕ} [Fact p.Prime] {R K L : Type*} [CommRing R]
    [CommRing K] [CommRing L] [Algebra R (WittVector p K)] [Algebra R (WittVector p L)]
    (f : K →+* L)
    (hf : ∀ r : R, WittVector.map f (algebraMap R (WittVector p K) r) =
      algebraMap R (WittVector p L) r) (x : WittVector p K) :
    f.wittVectorMapAlgHom hf x = WittVector.map f x := by
  rfl

end RingHom
