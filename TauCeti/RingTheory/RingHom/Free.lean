/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.Flat

import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.Algebraize
import TauCeti.RingTheory.LocalRing.Module

/-!
# Free ring homomorphisms

A ring homomorphism `f : R →+* S` is *free* when `S` is a free `R`-module through `f`, in the
same way that `RingHom.Flat` and `RingHom.Finite` transport `Module.Flat` and `Module.Finite`
to ring homomorphisms. Phrasing freeness for a ring homomorphism rather than an algebra keeps the
module structure of `f.toAlgebra` apart from the multiplication of `R` on itself when `f` is an
endomorphism `R →+* R`, such as the Frobenius of a ring of characteristic `p`. Saying that `R` is
free over the image of an injective endomorphism `σ` is then `σ.Free`.

## Main definitions

* `RingHom.Free f`: `S` is a free `R`-module through `f : R →+* S`.

## Main results

* `RingHom.free_algebraMap_iff`: for an `R`-algebra `S`, `(algebraMap R S).Free` is
  `Module.Free R S`.
* `RingHom.Free.comp`: free ring homomorphisms compose.
* `RingHom.Free.pow`: every iterate of a free endomorphism is free.
* `RingHom.Free.of_bijective`: a ring isomorphism is free.
* `RingHom.Free.of_bijective_sum_mul`: `f : R →+* S` is free if some finite family `v` in `S`
  writes every element uniquely as `∑ i, v i * f (a i)`.
* `RingHom.Free.flat`: a free ring homomorphism is flat.
* `RingHom.faithfullyFlat_of_bijective_sum_mul`: `f : R →+* S` is faithfully flat if some
  nonempty finite family `v` in `S` writes every element uniquely as `∑ i, v i * f (a i)`.
* `RingHom.faithfullyFlat_of_basis_mul`: an algebra homomorphism `φ : A →ₐ[R] B` is faithfully
  flat if the products `v k * φ (b i)` of a nonempty finite family `v` in `B` with a basis `b`
  of `A` form a basis of `B` over `R`.
* `RingHom.Free.of_flat_of_finite`: over a local ring, a finite flat ring homomorphism is free.
* `RingHom.Free.exists_addMonoidHom_eq_one`: if `f : R →+* S` is free with `R` local, every
  `y ∉ f(𝔪) S` is sent to `1` by an additive map `S → R` that is linear along `f`.
-/

public section

namespace RingHom

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]

/-- A ring homomorphism `f : R →+* S` is free if `S` is a free `R`-module through `f`. -/
def Free (f : R →+* S) : Prop :=
  letI := f.toAlgebra
  Module.Free R S

/-- Unfolding `RingHom.Free`: `f` is free when `S` is a free `R`-module through `f`. -/
theorem free_iff (f : R →+* S) : f.Free ↔ letI := f.toAlgebra; Module.Free R S :=
  Iff.rfl

/-- For an `R`-algebra `S`, the structure map is free exactly when `S` is a free `R`-module. -/
@[simp]
theorem free_algebraMap_iff [Algebra R S] : (algebraMap R S).Free ↔ Module.Free R S := by
  rw [RingHom.Free, toAlgebra_algebraMap]

namespace Free

variable (R) in
/-- The identity of a semiring is free. -/
theorem id : (RingHom.id R).Free :=
  Module.Free.self R

/-- Free ring homomorphisms compose: if `S` is free over `R` through `f` and `T` is free over
`S` through `g`, then `T` is free over `R` through `g.comp f`. -/
theorem comp {f : R →+* S} {g : S →+* T} (hf : f.Free) (hg : g.Free) : (g.comp f).Free := by
  algebraize [f, g, g.comp f]
  have : Module.Free R S := hf
  have : Module.Free S T := hg
  exact Module.Free.trans (S := S)

/-- Every iterate `f ^ n` of a free endomorphism `f` is free. -/
theorem pow {f : R →+* R} (hf : f.Free) (n : ℕ) : (f ^ n).Free := by
  induction n with
  | zero => exact id R
  | succ n ih => rw [pow_succ, RingHom.mul_def]; exact hf.comp ih

/-- A bijective ring homomorphism is free: through it, `S` is free of rank one on `1`. -/
theorem of_bijective {f : R →+* S} (hf : Function.Bijective f) : f.Free := by
  algebraize [f]
  exact .of_equiv (LinearEquiv.ofBijective (Algebra.linearMap R S) hf)

/-- The map `a ↦ ∑ i, v i * f (a i)`, linear for the module structure of `S` through `f`. -/
private def sumMulLinearMap {ι : Type*} [Fintype ι] (f : R →+* S) (v : ι → S) :
    letI := f.toAlgebra; (ι → R) →ₗ[R] S :=
  letI := f.toAlgebra
  { toFun a := ∑ i, v i * f (a i)
    map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
    map_smul' c a := by
      simp [Finset.mul_sum, RingHom.smul_toAlgebra, mul_left_comm] }

/-- A ring homomorphism `f : R →+* S` is free if, for some finite family `v` in `S`, every
element of `S` is uniquely of the form `∑ i, v i * f (a i)`: then `v` is a basis of `S` over `R`
through `f`. Since `R` and `S` are different types here, this also applies to an endomorphism
`f : R →+* R` without confusing the module structure through `f` with multiplication. -/
theorem of_bijective_sum_mul {ι : Type*} [Fintype ι] {f : R →+* S} (v : ι → S)
    (hv : Function.Bijective fun a : ι → R ↦ ∑ i, v i * f (a i)) : f.Free := by
  algebraize [f]
  exact .of_equiv (LinearEquiv.ofBijective (sumMulLinearMap f v) hv)

end Free

open IsLocalRing in
/-- Let `f : R →+* S` be free with `R` local. An element `y ∉ f(𝔪) S` is sent to `1` by an
additive map `μ : S → R` that is linear along `f`, that is `μ (f a * x) = a * μ x`: in a basis of
`S` over `R`, some coordinate of `y` is a unit. For an endomorphism `f : R →+* R` this is a
functional on `R` over the image of `f`. -/
theorem Free.exists_addMonoidHom_eq_one [IsLocalRing R] {f : R →+* S} (hf : f.Free) {y : S}
    (hy : y ∉ (maximalIdeal R).map f) :
    ∃ μ : S →+ R, (∀ a x, μ (f a * x) = a * μ x) ∧ μ y = 1 := by
  let := f.toAlgebra
  have : Module.Free R S := hf
  obtain ⟨μ, hμ⟩ := Module.isUnimodular_iff.1 <|
    (Module.isUnimodular_iff_notMem_maximalIdeal_smul_top (R := R) (m := y)).2
      (by rwa [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, RingHom.algebraMap_toAlgebra])
  exact ⟨μ.toAddMonoidHom, fun a x ↦ by simpa [RingHom.smul_toAlgebra] using μ.map_smul a x, hμ⟩

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A free ring homomorphism is flat. -/
theorem Free.flat {f : R →+* S} (hf : f.Free) : f.Flat := by
  algebraize [f]
  have : Module.Free R S := hf
  exact Module.Flat.of_free

/-- A ring homomorphism `f : R →+* S` is faithfully flat if, for some nonempty finite family `v`
in `S`, every element of `S` is uniquely of the form `∑ i, v i * f (a i)`: then `S` is free over
`R` through `f` with the nonempty basis `v`. -/
theorem faithfullyFlat_of_bijective_sum_mul {ι : Type*} [Fintype ι] [Nonempty ι] {f : R →+* S}
    (v : ι → S) (hv : Function.Bijective fun a : ι → R ↦ ∑ i, v i * f (a i)) :
    f.FaithfullyFlat := by
  algebraize [f]
  exact .of_linearEquiv _ _
    ((Finsupp.linearEquivFunOnFinite R R ι).trans
      (LinearEquiv.ofBijective (Free.sumMulLinearMap f v) hv)).symm

/-- Let `φ : A →ₐ[R] B` be a homomorphism of `R`-algebras, `b` a basis of `A` over `R` and `v` a
nonempty finite family in `B`. If the products `v k * φ (b i)` form a basis of `B` over `R`, then
`φ` is faithfully flat: `v` is a basis of `B` over `A` through `φ`. -/
theorem faithfullyFlat_of_basis_mul {A B ι κ : Type*} [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] [_root_.Finite κ] [Nonempty κ] (φ : A →ₐ[R] B) (b : Module.Basis ι R A)
    (v : κ → B)
    (β : Module.Basis (ι × κ) R B) (hβ : ∀ i k, β (i, k) = v k * φ (b i)) :
    φ.toRingHom.FaithfullyFlat := by
  have := Fintype.ofFinite κ
  refine faithfullyFlat_of_bijective_sum_mul v ?_
  -- The map `a ↦ ∑ k, v k * φ (a k)` is `R`-linear and sends the basis of `κ → A` built from
  -- `b` to the basis `β`, so it is an isomorphism.
  let P : Module.Basis (Σ _ : κ, ι) R (κ → A) := Pi.basis fun _ ↦ b
  let Ψ : (κ → A) →ₗ[R] B :=
    { toFun a := ∑ k, v k * φ (a k)
      map_add' a a' := by simp [mul_add, Finset.sum_add_distrib]
      map_smul' c a := by simp [Finset.smul_sum] }
  have hΨ : Ψ = (P.equiv β ((Equiv.sigmaEquivProd κ ι).trans (Equiv.prodComm κ ι))).toLinearMap :=
    P.ext fun ⟨k, i⟩ ↦ by
      classical
      rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply]
      simp [P, Ψ, Pi.single_apply, apply_ite φ, hβ]
  -- The function in the goal is the underlying function of the local linear map `Ψ`.
  change Function.Bijective Ψ
  rw [hΨ]
  exact LinearEquiv.bijective _

/-- Over a local ring, a finite flat ring homomorphism is free. -/
theorem Free.of_flat_of_finite [IsLocalRing R] {f : R →+* S} (hf : f.Flat) (hf' : f.Finite) :
    f.Free := by
  algebraize [f]
  have : Module.Flat R S := hf
  have : Module.Finite R S := hf'
  exact Module.free_of_flat_of_isLocalRing

end CommRing

end RingHom
