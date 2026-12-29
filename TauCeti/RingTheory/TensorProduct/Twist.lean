/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.LinearAlgebra.TensorProduct.Along

import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Twisting an algebra along an endomorphism of its scalars

Let `k` be a commutative semiring, `φ : k →+* k` a ring endomorphism and `A` a commutative
`k`-algebra. The *twist* `A^(φ)` of `A` along `φ` is the scalar extension `k ⊗_{k,φ} A`, in which
`k` is regarded as a `k`-algebra through `φ`, so that the balancing relation reads
`μ ⊗ (λ • a) = (φ λ * μ) ⊗ a`. It is a commutative `k`-algebra through its left factor. For a
perfect ring `k` of characteristic `p` and `φ` its Frobenius `λ ↦ λ ^ p`, this is the Frobenius
twist `A^(p)` of `A`.

The tautological map `a ↦ 1 ⊗ a`, `TauCeti.AlgebraTwist.mk`, is `φ`-semilinear:
`mk (λ • a) = φ λ • mk a`. It is universal among `φ`-semilinear ring homomorphisms out of `A`:
these correspond to the `k`-algebra homomorphisms out of `A^(φ)`
(`TauCeti.AlgebraTwist.liftEquiv`). The twist is functorial in `k`-algebra homomorphisms. Its
underlying `k`-module is the twist `TauCeti.TensorAlong φ A` of the `k`-module `A`
(`TauCeti.AlgebraTwist.moduleTwistEquiv`), whose universal property for `φ`-semilinear maps,
functoriality and rank are developed with `TauCeti.TensorAlong`.

When `φ` is bijective, for instance the Frobenius of a perfect ring, the tautological map is a
ring isomorphism `A ≃+* A^(φ)`, under which the scalar `λ` acts on `A` as `φ⁻¹ λ`
(`TauCeti.AlgebraTwist.untwistEquiv_smul`). This is the same-vector model of the twist. For `A = k`
the twist is `k` itself, by `μ ⊗ a ↦ μ * φ a`, under which the tautological map is `φ`
(`TauCeti.AlgebraTwist.selfEquiv`).

Without a further choice the twist is not identified with `A` as a `k`-algebra. Such a choice is a
form: an `R`-algebra `A₀` with `A = k ⊗[R] A₀`, where `φ = ψ` is an `R`-algebra endomorphism of
`k`. Then `ψ ⊗ id`, which fixes `A₀` and applies `ψ` to scalars, is a `ψ`-semilinear endomorphism
of `k ⊗[R] A₀`, and it identifies the twist of `k ⊗[R] A₀` with `k ⊗[R] A₀`
(`TauCeti.AlgebraTwist.formEquiv`). A `ψ`-semilinear ring homomorphism `f` out of `k ⊗[R] A₀`
is then linearized to the unique `k`-algebra homomorphism `L` with `L ∘ (ψ ⊗ id) = f`
(`TauCeti.AlgebraTwist.linearize`). When `ψ` is invertible, `L = f ∘ (ψ⁻¹ ⊗ id)`: the inverse
of `ψ` is applied on the source. For `R = 𝔽_p` and the Frobenius of a perfect `𝔽_p`-algebra `k`,
`FiniteField.frobeniusAlgEquiv (ZMod p) k p`, this linearizes Frobenius-semilinear maps along an
`𝔽_p`-form.

This is the algebraic counterpart of the Frobenius twist of a scheme over a base of characteristic
`p`, `TauCeti.AlgebraicGeometry.Frobenius.Twist`, there a pullback along the absolute Frobenius of
the base; here the twist is along an arbitrary endomorphism of the coefficients, with its
universal property for semilinear maps.

## Main definitions

* `TauCeti.AlgebraTwist φ A`: the twist `k ⊗_{k,φ} A` of the `k`-algebra `A` along `φ`.
* `TauCeti.AlgebraTwist.mk`: the tautological `φ`-semilinear map `A →+* A^(φ)`.
* `TauCeti.AlgebraTwist.tensorEquiv`: the twist as the tensor product `Coeff φ ⊗[k] A`, as rings.
* `TauCeti.AlgebraTwist.liftRingHom`: the ring homomorphism `A^(φ) →+* B` given by compatible ring
  homomorphisms on the scalars and on `A`.
* `TauCeti.AlgebraTwist.lift`, `TauCeti.AlgebraTwist.liftEquiv`: the `k`-algebra homomorphism
  `A^(φ) →ₐ[k] B` induced by a `φ`-semilinear ring homomorphism `A →+* B`, and the resulting
  equivalence.
* `TauCeti.AlgebraTwist.map`: functoriality in `k`-algebra homomorphisms.
* `TauCeti.AlgebraTwist.mapSemilinear`: the `k`-algebra homomorphism `A^(θ ∘ σ) →ₐ[k] A'^(θ)`
  induced by a `σ`-semilinear ring homomorphism `A →+* A'`.
* `TauCeti.AlgebraTwist.mapRingHom`: functoriality in the pair of the scalars and the algebra.
* `TauCeti.AlgebraTwist.untwistEquiv`: for bijective `φ`, the ring isomorphism `A^(φ) ≃+* A`.
* `TauCeti.AlgebraTwist.selfEquiv`: the `k`-algebra isomorphism `k^(φ) ≃ₐ[k] k`.
* `TauCeti.AlgebraTwist.idEquiv`: the `k`-algebra isomorphism `A^(id) ≃ₐ[k] A`.
* `TauCeti.AlgebraTwist.formEquiv`: for an `R`-algebra endomorphism `ψ` of `k`, the
  `k`-algebra isomorphism `(k ⊗[R] A₀)^(ψ) ≃ₐ[k] k ⊗[R] A₀` induced by `ψ ⊗ id`.
* `TauCeti.AlgebraTwist.linearize`: the linearization along the form `A₀` of a `ψ`-semilinear
  ring homomorphism out of `k ⊗[R] A₀`.
* `TauCeti.AlgebraTwist.moduleTwistEquiv`: the `k`-module underlying `A^(φ)` is the extension of
  scalars `TauCeti.TensorAlong φ A` of the `k`-module `A` along `φ`, the twist of a `k`-module.

## Main results

* `TauCeti.AlgebraTwist.mk_smul`: the balancing relation `mk (λ • a) = φ λ • mk a`.
* `TauCeti.AlgebraTwist.algHom_ext`: `k`-algebra homomorphisms out of `A^(φ)` are determined by
  their composites with `mk`; `TauCeti.AlgebraTwist.ringHom_ext` is the version for ring
  homomorphisms.
* `TauCeti.AlgebraTwist.quotientMap_map_bijective`: a homomorphism which is bijective modulo an
  ideal remains so after twisting.
* `TauCeti.AlgebraTwist.mk_bijective`: for bijective `φ`, the tautological map is bijective.
* `TauCeti.AlgebraTwist.linearize_map`, `TauCeti.AlgebraTwist.eq_linearize_iff`: the
  linearization `L` is the unique `k`-algebra homomorphism with `L ∘ (ψ ⊗ id) = f`.
* `TauCeti.AlgebraTwist.linearize_apply_of_algEquiv`: for invertible `ψ`, `L = f ∘ (ψ⁻¹ ⊗ id)`.

## References

* T. Feng, *Smith theory and cyclic base change functoriality*, Forum Math. Pi **12** (2024),
  e1, Construction 5.17.
* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. (2) **183** (2016), §2.1.
-/

public section

open TensorProduct

namespace TauCeti

variable {k : Type*} [CommSemiring k] (φ : k →+* k)

/-- The coefficients of the twist along `φ`: a copy of the semiring `k`, regarded as a `k`-algebra
through `φ`. It is a separate type so that this `k`-algebra structure is never confused with the
`k`-algebra structure of `k` over itself. -/
@[ext]
structure AlgebraTwist.Coeff (φ : k →+* k) where
  /-- The coefficient given by an element of `k`. -/
  of ::
  /-- The element of `k` underlying a coefficient. -/
  val : k

namespace AlgebraTwist

/-- The coefficients are a copy of `k`. -/
def Coeff.equiv : Coeff φ ≃ k where
  toFun := Coeff.val
  invFun := Coeff.of
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem Coeff.equiv_apply (c : Coeff φ) : Coeff.equiv φ c = c.val :=
  (rfl)

@[simp]
theorem Coeff.equiv_symm_apply (μ : k) : (Coeff.equiv φ).symm μ = Coeff.of μ :=
  (rfl)

instance : CommSemiring (Coeff φ) :=
  (Coeff.equiv φ).commSemiring

@[simp]
theorem Coeff.of_val (c : Coeff φ) : Coeff.of c.val = c :=
  (rfl)

@[simp]
theorem Coeff.val_zero : (0 : Coeff φ).val = 0 :=
  (rfl)

@[simp]
theorem Coeff.val_one : (1 : Coeff φ).val = 1 :=
  (rfl)

@[simp]
theorem Coeff.val_add (c d : Coeff φ) : (c + d).val = c.val + d.val :=
  (rfl)

@[simp]
theorem Coeff.val_mul (c d : Coeff φ) : (c * d).val = c.val * d.val :=
  (rfl)

/-- For an endomorphism of a commutative ring, the coefficients are a commutative ring. -/
instance {k : Type*} [CommRing k] (φ : k →+* k) : CommRing (Coeff φ) :=
  (Coeff.equiv φ).commRing

@[simp]
theorem Coeff.val_neg {k : Type*} [CommRing k] (φ : k →+* k) (c : Coeff φ) : (-c).val = -c.val :=
  (rfl)

@[simp]
theorem Coeff.val_sub {k : Type*} [CommRing k] (φ : k →+* k) (c d : Coeff φ) :
    (c - d).val = c.val - d.val :=
  (rfl)

/-- The identification of `k` with the coefficients of the twist, as rings. -/
def Coeff.ringEquiv : k ≃+* Coeff φ :=
  (Coeff.equiv φ).ringEquiv.symm

@[simp]
theorem Coeff.ringEquiv_apply (μ : k) : Coeff.ringEquiv φ μ = Coeff.of μ :=
  (rfl)

@[simp]
theorem Coeff.ringEquiv_symm_apply (c : Coeff φ) : (Coeff.ringEquiv φ).symm c = c.val :=
  (rfl)

instance : Algebra k (Coeff φ) :=
  ((Coeff.ringEquiv φ : k →+* Coeff φ).comp φ).toAlgebra

/-- The scalar `λ` acts on the coefficients through `φ`: its image is `φ λ`. -/
@[simp]
theorem Coeff.algebraMap_apply (μ : k) : algebraMap k (Coeff φ) μ = Coeff.of (φ μ) :=
  (rfl)

/-- The scalar `λ` multiplies a coefficient by `φ λ`. -/
@[simp]
theorem Coeff.val_smul (μ : k) (c : Coeff φ) : (μ • c).val = φ μ * c.val :=
  (rfl)

end AlgebraTwist

variable (A : Type*) [CommSemiring A] [Algebra k A]

/-- The twist `A^(φ) = k ⊗_{k,φ} A` of a commutative `k`-algebra `A` along a ring endomorphism
`φ` of `k`: the scalar extension of `A` along `φ`, a `k`-algebra through its left factor. For the
Frobenius of a perfect ring of characteristic `p`, this is the Frobenius twist `A^(p)`. -/
@[expose]
def AlgebraTwist : Type _ :=
  AlgebraTwist.Coeff φ ⊗[k] A

namespace AlgebraTwist

instance : CommSemiring (AlgebraTwist φ A) :=
  inferInstanceAs (CommSemiring (Coeff φ ⊗[k] A))

/-- The twist is a `k`-algebra through its left factor `Coeff φ`, on which `k` acts by
multiplication, not through `φ`. -/
instance : Algebra k (AlgebraTwist φ A) :=
  Algebra.compHom (Coeff φ ⊗[k] A) (Coeff.ringEquiv φ : k →+* Coeff φ)

/-- The twist along an endomorphism of a commutative ring is a commutative ring, with negation
multiplication by the scalar `-1`. -/
instance {k : Type*} [CommRing k] (φ : k →+* k) (A : Type*) [CommSemiring A] [Algebra k A] :
    CommRing (AlgebraTwist φ A) :=
  { Algebra.semiringToRing k, (inferInstance : CommSemiring (AlgebraTwist φ A)) with }

/-- The twist as the tensor product `Coeff φ ⊗[k] A` it is defined to be, as rings. This is not a
`k`-algebra isomorphism: the tensor product is a `k`-algebra through `φ`. -/
def tensorEquiv : Coeff φ ⊗[k] A ≃+* AlgebraTwist φ A :=
  RingEquiv.refl _

/-- The tautological map `a ↦ 1 ⊗ a` from `A` to its twist. It is `φ`-semilinear
(`TauCeti.AlgebraTwist.mk_smul`). -/
def mk : A →+* AlgebraTwist φ A :=
  (tensorEquiv φ A : Coeff φ ⊗[k] A →+* AlgebraTwist φ A).comp
    (Algebra.TensorProduct.includeRight : A →ₐ[k] Coeff φ ⊗[k] A).toRingHom

private theorem mk_apply (a : A) : mk φ A a = tensorEquiv φ A (1 ⊗ₜ a) :=
  (rfl)

@[simp]
theorem tensorEquiv_symm_mk (a : A) : (tensorEquiv φ A).symm (mk φ A a) = 1 ⊗ₜ a :=
  (rfl)

/-- The structure map of the twist is that of the base change `Coeff φ ⊗[k] A`, up to the
isomorphisms `Coeff.ringEquiv` and `tensorEquiv`. -/
theorem algebraMap_eq_tensorEquiv_comp :
    algebraMap k (AlgebraTwist φ A) =
      ((tensorEquiv φ A : Coeff φ ⊗[k] A →+* AlgebraTwist φ A).comp
        (algebraMap (Coeff φ) (Coeff φ ⊗[k] A))).comp (Coeff.ringEquiv φ : k →+* Coeff φ) :=
  (rfl)

private theorem algebraMap_apply (μ : k) :
    algebraMap k (AlgebraTwist φ A) μ = tensorEquiv φ A (Coeff.of μ ⊗ₜ 1) := by
  simp [algebraMap_eq_tensorEquiv_comp, Algebra.TensorProduct.algebraMap_apply]

/-- The element `λ • mk a` of the twist is `λ ⊗ a`. -/
theorem smul_mk_eq_tensorEquiv (μ : k) (a : A) :
    μ • mk φ A a = tensorEquiv φ A (Coeff.of μ ⊗ₜ a) := by
  rw [Algebra.smul_def, algebraMap_apply, mk_apply, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

@[simp]
theorem tensorEquiv_tmul (c : Coeff φ) (a : A) :
    tensorEquiv φ A (c ⊗ₜ a) = c.val • mk φ A a := by
  rw [smul_mk_eq_tensorEquiv, Coeff.of_val]

/-- The tautological map is `φ`-semilinear on scalars: `mk λ = φ λ`. -/
@[simp]
theorem mk_algebraMap (μ : k) :
    mk φ A (algebraMap k A μ) = algebraMap k (AlgebraTwist φ A) (φ μ) := by
  rw [mk_apply, ← Algebra.TensorProduct.tmul_one_eq_one_tmul, Coeff.algebraMap_apply,
    algebraMap_apply]

/-- The balancing relation of the twist: the tautological map is `φ`-semilinear,
`mk (λ • a) = φ λ • mk a`. -/
@[simp]
theorem mk_smul (μ : k) (a : A) : mk φ A (μ • a) = φ μ • mk φ A a := by
  rw [Algebra.smul_def, map_mul, mk_algebraMap, ← Algebra.smul_def]

/-- Induction on the twist: every element is a finite sum of elements `λ • mk a`. -/
@[elab_as_elim]
theorem induction_on {motive : AlgebraTwist φ A → Prop} (x : AlgebraTwist φ A)
    (smul_mk : ∀ (μ : k) (a : A), motive (μ • mk φ A a))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  obtain ⟨x, rfl⟩ := (tensorEquiv φ A).surjective x
  induction x using TensorProduct.inductionOn with
  | tmul c a =>
    rw [tensorEquiv_tmul]
    exact smul_mk _ a
  | add x y hx hy => simpa using add _ _ hx hy

/-- `k`-algebra homomorphisms out of the twist are determined by their composites with the
tautological map. -/
@[ext]
theorem algHom_ext {B : Type*} [Semiring B] [Algebra k B] {f g : AlgebraTwist φ A →ₐ[k] B}
    (h : ∀ a, f (mk φ A a) = g (mk φ A a)) : f = g := by
  ext x
  induction x using induction_on with
  | smul_mk μ a => simp [h]
  | add x y hx hy => simp [hx, hy]

/-- Ring homomorphisms out of the twist are determined by their values on the scalars and by their
composites with the tautological map. -/
theorem ringHom_ext {B : Type*} [NonAssocSemiring B] {f g : AlgebraTwist φ A →+* B}
    (hk : ∀ μ, f (algebraMap k _ μ) = g (algebraMap k _ μ)) (h : ∀ a, f (mk φ A a) = g (mk φ A a)) :
    f = g := by
  ext x
  induction x using induction_on with
  | smul_mk μ a => simp only [Algebra.smul_def, map_mul, hk, h]
  | add x y hx hy => simp only [map_add, hx, hy]

section liftRingHom

variable {B : Type*} [Semiring B] (g : k →+* B) (f : A →+* B)
  (hg : ∀ μ a, Commute (g μ) (f a)) (h : ∀ μ, f (algebraMap k A μ) = g (φ μ))

/-- The ring homomorphism `A^(φ) →+* B` given by a ring homomorphism `g : k →+* B` on the
coefficients and a ring homomorphism `f : A →+* B` which have commuting images and agree on `k`, in
the sense that `f λ = g (φ λ)`. It sends `λ ⊗ a` to `g λ * f a`. For a `k`-algebra `B` and `g` its
structure map, this is the `k`-algebra homomorphism `TauCeti.AlgebraTwist.lift`. -/
noncomputable def liftRingHom : AlgebraTwist φ A →+* B :=
  (Algebra.TensorProduct.liftRingHomOfCommute
    (g.comp ((Coeff.ringEquiv φ).symm : Coeff φ →+* k)) f
    (RingHom.ext fun μ ↦ by simpa using (h μ).symm) fun _ _ ↦ hg _ _).comp
    ((tensorEquiv φ A).symm : AlgebraTwist φ A →+* Coeff φ ⊗[k] A)

private theorem liftRingHom_tensorEquiv_tmul (c : Coeff φ) (a : A) :
    liftRingHom φ A g f hg h (tensorEquiv φ A (c ⊗ₜ a)) = g c.val * f a := by
  simp [liftRingHom, -tensorEquiv_tmul]

/-- The induced ring homomorphism sends `λ ⊗ a` to `g λ * f a`. -/
theorem liftRingHom_smul_mk (μ : k) (a : A) :
    liftRingHom φ A g f hg h (μ • mk φ A a) = g μ * f a := by
  rw [smul_mk_eq_tensorEquiv, liftRingHom_tensorEquiv_tmul]

@[simp]
theorem liftRingHom_mk (a : A) : liftRingHom φ A g f hg h (mk φ A a) = f a := by
  simpa using liftRingHom_smul_mk φ A g f hg h 1 a

@[simp]
theorem liftRingHom_algebraMap (μ : k) :
    liftRingHom φ A g f hg h (algebraMap k (AlgebraTwist φ A) μ) = g μ := by
  rw [Algebra.algebraMap_eq_smul_one, ← map_one (mk φ A), liftRingHom_smul_mk, map_one, mul_one]

/-- The induced ring homomorphism is semilinear over `g`: scalars of the twist act on the target
through `g`. -/
@[simp]
theorem liftRingHom_smul (μ : k) (x : AlgebraTwist φ A) :
    liftRingHom φ A g f hg h (μ • x) = g μ * liftRingHom φ A g f hg h x := by
  rw [Algebra.smul_def, map_mul, liftRingHom_algebraMap]

end liftRingHom

variable {B : Type*} [Semiring B] [Algebra k B]

/-- The `k`-algebra homomorphism `A^(φ) →ₐ[k] B` induced by a `φ`-semilinear ring homomorphism
`f : A →+* B`, sending `λ ⊗ a` to `λ • f a`. -/
noncomputable def lift (f : A →+* B) (hf : ∀ μ, f (algebraMap k A μ) = algebraMap k B (φ μ)) :
    AlgebraTwist φ A →ₐ[k] B :=
  { liftRingHom φ A (algebraMap k B) f (fun μ a ↦ Algebra.commutes μ (f a)) hf with
    commutes' := liftRingHom_algebraMap φ A (algebraMap k B) f _ hf }

@[simp]
theorem lift_mk (f : A →+* B) (hf : ∀ μ, f (algebraMap k A μ) = algebraMap k B (φ μ)) (a : A) :
    lift φ A f hf (mk φ A a) = f a :=
  liftRingHom_mk φ A _ f (fun μ a ↦ Algebra.commutes μ (f a)) hf a

/-- **The universal property of the twist.** The `φ`-semilinear ring homomorphisms `A →+* B`
correspond to the `k`-algebra homomorphisms `A^(φ) →ₐ[k] B`, by composition with the tautological
map. -/
noncomputable def liftEquiv :
    {f : A →+* B // ∀ μ, f (algebraMap k A μ) = algebraMap k B (φ μ)} ≃
      (AlgebraTwist φ A →ₐ[k] B) where
  toFun f := lift φ A f.val f.property
  invFun F := ⟨(F : AlgebraTwist φ A →+* B).comp (mk φ A), fun μ ↦ by simp⟩
  left_inv f := Subtype.ext <| RingHom.ext fun a ↦ lift_mk φ A f.val f.property a
  right_inv F := algHom_ext φ A fun a ↦ lift_mk φ A _ _ a

@[simp]
theorem liftEquiv_apply (f : {f : A →+* B // ∀ μ, f (algebraMap k A μ) = algebraMap k B (φ μ)}) :
    liftEquiv φ A f = lift φ A f.val f.property :=
  (rfl)

@[simp]
theorem coe_liftEquiv_symm_apply (F : AlgebraTwist φ A →ₐ[k] B) :
    ((liftEquiv φ A).symm F : A →+* B) = (F : AlgebraTwist φ A →+* B).comp (mk φ A) :=
  (rfl)

section map

variable {A} {A' A'' : Type*} [CommSemiring A'] [Algebra k A'] [CommSemiring A''] [Algebra k A'']

/-- The twist is functorial: a `k`-algebra homomorphism `A →ₐ[k] A'` induces
`A^(φ) →ₐ[k] A'^(φ)`, sending `λ ⊗ a` to `λ ⊗ g a`. -/
noncomputable def map (g : A →ₐ[k] A') : AlgebraTwist φ A →ₐ[k] AlgebraTwist φ A' :=
  lift φ A ((mk φ A').comp g.toRingHom) fun μ ↦ by simp

@[simp]
theorem map_mk (g : A →ₐ[k] A') (a : A) : map φ g (mk φ A a) = mk φ A' (g a) :=
  lift_mk φ A _ _ a

@[simp]
theorem map_id : map φ (AlgHom.id k A) = AlgHom.id k (AlgebraTwist φ A) := by
  ext; simp

theorem map_comp (g : A →ₐ[k] A') (g' : A' →ₐ[k] A'') :
    map φ (g'.comp g) = (map φ g').comp (map φ g) := by
  ext; simp

/-- If a homomorphism `g : A →ₐ[k] A'` of algebras over a ring induces a bijection
`A ⧸ I → A' ⧸ I'`, then the induced homomorphism of twists is bijective modulo the extensions `J`
and `J'` of `I` and `I'`. -/
theorem quotientMap_map_bijective {k A A' : Type*} [CommRing k] (φ : k →+* k) [CommRing A]
    [Algebra k A] [CommRing A'] [Algebra k A'] (g : A →ₐ[k] A') {I : Ideal A} {I' : Ideal A'}
    {hg : I ≤ I'.comap g.toRingHom}
    (h : Function.Bijective (Ideal.quotientMap I' g.toRingHom hg))
    {J : Ideal (AlgebraTwist φ A)} (hJ : I.map (mk φ A) = J)
    {J' : Ideal (AlgebraTwist φ A')} (hJ' : I'.map (mk φ A') = J')
    {H : J ≤ J'.comap (map φ g).toRingHom} :
    Function.Bijective (Ideal.quotientMap J' (map φ g).toRingHom H) := by
  let e := RingEquiv.ofBijective _ h
  -- The inverse sends `μ ⊗ a'` to the class of `μ ⊗ a`, for `a` with `g a ≡ a'`.
  let q : A' →+* AlgebraTwist φ A ⧸ J :=
    (Ideal.quotientMap J (mk φ A) (Ideal.map_le_iff_le_comap.mp hJ.le)).comp
      (e.symm.toRingHom.comp (Ideal.Quotient.mk I'))
  have hq (a : A) : q (g a) = Ideal.Quotient.mk _ (mk φ A a) := by
    have : e.symm (Ideal.Quotient.mk _ (g a)) = Ideal.Quotient.mk _ a :=
      e.symm_apply_eq.mpr (Ideal.quotientMap_mk (H := hg)).symm
    simp [q, this]
  let v : AlgebraTwist φ A' →ₐ[k] AlgebraTwist φ A ⧸ J :=
    lift φ A' q fun μ ↦ by rw [← g.commutes, hq, mk_algebraMap, Ideal.Quotient.mk_algebraMap]
  have hv : v.comp (map φ g) = Ideal.Quotient.mkₐ k _ := algHom_ext _ _ fun a ↦ by simp [v, hq]
  have hv' : J' ≤ RingHom.ker v.toRingHom := by
    rw [← hJ', Ideal.map_le_iff_le_comap]
    intro x hx
    simp [v, q, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  refine ⟨Ideal.quotientMap_injective' fun x hx ↦ ?_, fun y ↦ ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k, ← hv]
    exact hv' hx
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction y using induction_on with
    | smul_mk μ a' =>
      obtain ⟨x, hx⟩ := h.2 (Ideal.Quotient.mk _ a')
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine ⟨Ideal.Quotient.mk _ (μ • mk φ A a), ?_⟩
      have := congr(Ideal.quotientMap J' (mk φ A') (Ideal.map_le_iff_le_comap.mp hJ'.le) $hx)
      simp only [Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
      simp [Algebra.smul_def, this]
    | add x y hx hy =>
      obtain ⟨x', hx⟩ := hx
      obtain ⟨y', hy⟩ := hy
      exact ⟨x' + y', by rw [map_add, map_add, hx, hy]⟩

variable {φ} {θ χ σ : k →+* k}

/-- A homomorphism that is semilinear on the algebras induces a `k`-algebra homomorphism of twists,
the semilinearity being absorbed by the twist: for `f : A →+* A'` semilinear over the endomorphism
`σ` of `k` and `φ = θ ∘ σ`, it is `A^(φ) →ₐ[k] A'^(θ)`, sending `λ ⊗ a` to `λ ⊗ f a`. For `σ = id`
it is `TauCeti.AlgebraTwist.map`. -/
noncomputable def mapSemilinear (hφ : φ = θ.comp σ) (f : A →+* A')
    (hf : ∀ μ, f (algebraMap k A μ) = algebraMap k A' (σ μ)) :
    AlgebraTwist φ A →ₐ[k] AlgebraTwist θ A' :=
  lift φ A ((mk θ A').comp f) fun μ ↦ by simp [hf, hφ]

@[simp]
theorem mapSemilinear_mk (hφ : φ = θ.comp σ) (f : A →+* A')
    (hf : ∀ μ, f (algebraMap k A μ) = algebraMap k A' (σ μ)) (a : A) :
    mapSemilinear hφ f hf (mk φ A a) = mk θ A' (f a) :=
  lift_mk φ A _ _ a

/-- The homomorphism of twists induced by a `k`-algebra homomorphism, regarded as semilinear over
the identity, is `TauCeti.AlgebraTwist.map`. -/
theorem mapSemilinear_eq_map (g : A →ₐ[k] A') :
    mapSemilinear (θ.comp_id).symm (g : A →+* A') (fun μ ↦ g.commutes μ) = map θ g :=
  algHom_ext θ A fun a ↦ (mapSemilinear_mk _ _ _ a).trans (map_mk θ g a).symm

/-- The homomorphisms of twists induced by semilinear homomorphisms compose, the endomorphisms of
the scalars being composed as well. -/
theorem mapSemilinear_comp {σ' : k →+* k} (hφ : φ = θ.comp σ) (f : A →+* A')
    (hf : ∀ μ, f (algebraMap k A μ) = algebraMap k A' (σ μ)) (hθ : θ = χ.comp σ') (f' : A' →+* A'')
    (hf' : ∀ μ, f' (algebraMap k A' μ) = algebraMap k A'' (σ' μ)) :
    (mapSemilinear hθ f' hf').comp (mapSemilinear hφ f hf) =
      mapSemilinear (σ := σ'.comp σ) (by rw [hφ, hθ, RingHom.comp_assoc]) (f'.comp f)
        fun μ ↦ by simp [hf, hf'] := by
  ext; simp

end map

section BaseChange

variable {A} {φ} {k' : Type*} [CommSemiring k'] {φ' : k' →+* k'} {A' : Type*} [CommSemiring A']
  [Algebra k' A']

/-- The twist is functorial in the pair of the scalars and the algebra: a ring homomorphism
`f : k →+* k'` that intertwines `φ` and `φ'`, and a ring homomorphism `g : A →+* A'` over `f`,
induce `A^(φ) →+* A'^(φ')`, sending `λ ⊗ a` to `f λ ⊗ g a`. -/
noncomputable def mapRingHom (f : k →+* k') (hf : ∀ μ, f (φ μ) = φ' (f μ)) (g : A →+* A')
    (hg : ∀ μ, g (algebraMap k A μ) = algebraMap k' A' (f μ)) :
    AlgebraTwist φ A →+* AlgebraTwist φ' A' :=
  liftRingHom φ A ((algebraMap k' _).comp f) ((mk φ' A').comp g) (fun _ _ ↦ .all _ _)
    fun μ ↦ by simp [hf, hg]

@[simp]
theorem mapRingHom_mk (f : k →+* k') (hf : ∀ μ, f (φ μ) = φ' (f μ)) (g : A →+* A')
    (hg : ∀ μ, g (algebraMap k A μ) = algebraMap k' A' (f μ)) (a : A) :
    mapRingHom f hf g hg (mk φ A a) = mk φ' A' (g a) :=
  liftRingHom_mk φ A _ _ _ _ a

@[simp]
theorem mapRingHom_algebraMap (f : k →+* k') (hf : ∀ μ, f (φ μ) = φ' (f μ)) (g : A →+* A')
    (hg : ∀ μ, g (algebraMap k A μ) = algebraMap k' A' (f μ)) (μ : k) :
    mapRingHom f hf g hg (algebraMap k _ μ) = algebraMap k' _ (f μ) :=
  liftRingHom_algebraMap φ A _ _ _ _ μ

/-- The homomorphism of twists induced by a map of pairs is semilinear over the map of the
scalars. -/
@[simp]
theorem mapRingHom_smul (f : k →+* k') (hf : ∀ μ, f (φ μ) = φ' (f μ)) (g : A →+* A')
    (hg : ∀ μ, g (algebraMap k A μ) = algebraMap k' A' (f μ)) (μ : k) (x : AlgebraTwist φ A) :
    mapRingHom f hf g hg (μ • x) = f μ • mapRingHom f hf g hg x := by
  rw [Algebra.smul_def, map_mul, mapRingHom_algebraMap, ← Algebra.smul_def]

/-- The identity pair induces the identity of the twist. -/
@[simp]
theorem mapRingHom_id :
    mapRingHom (RingHom.id k) (φ := φ) (φ' := φ) (fun _ ↦ rfl) (RingHom.id A) (fun _ ↦ rfl) =
      RingHom.id (AlgebraTwist φ A) :=
  ringHom_ext φ A (fun μ ↦ by simp) fun a ↦ by simp

/-- The homomorphisms of twists induced by maps of pairs compose. -/
theorem mapRingHom_comp {k'' : Type*} [CommSemiring k''] {φ'' : k'' →+* k''} {A'' : Type*}
    [CommSemiring A''] [Algebra k'' A''] (f : k →+* k') (hf : ∀ μ, f (φ μ) = φ' (f μ))
    (g : A →+* A') (hg : ∀ μ, g (algebraMap k A μ) = algebraMap k' A' (f μ)) (f' : k' →+* k'')
    (hf' : ∀ μ, f' (φ' μ) = φ'' (f' μ)) (g' : A' →+* A'')
    (hg' : ∀ μ, g' (algebraMap k' A' μ) = algebraMap k'' A'' (f' μ)) :
    (mapRingHom f' hf' g' hg').comp (mapRingHom f hf g hg) =
      mapRingHom (φ := φ) (φ' := φ'') (f'.comp f) (fun μ ↦ by simp [hf, hf']) (g'.comp g)
        fun μ ↦ by simp [hg, hg'] :=
  ringHom_ext φ A (fun μ ↦ by simp) fun a ↦ by simp

end BaseChange

section Bijective

variable {φ}

/-- For bijective `φ`, the coefficients `Coeff φ` are `k` as a `k`-algebra, by `c ↦ φ⁻¹ c`. -/
private noncomputable def coeffAlgEquiv (hφ : Function.Bijective φ) : Coeff φ ≃ₐ[k] k :=
  AlgEquiv.ofCommutes ((Coeff.ringEquiv φ).symm.trans (RingEquiv.ofBijective φ hφ).symm)
    fun μ ↦ by simp [RingEquiv.symm_apply_eq]

/-- For bijective `φ`, the twist is isomorphic to `A` as a ring, inverting the tautological map:
`λ ⊗ a ↦ φ⁻¹ λ • a`. Under this isomorphism `λ` acts on `A` as `φ⁻¹ λ`
(`TauCeti.AlgebraTwist.untwistEquiv_smul`). -/
noncomputable def untwistEquiv (hφ : Function.Bijective φ) : AlgebraTwist φ A ≃+* A :=
  (tensorEquiv φ A).symm.trans
    ((Algebra.TensorProduct.congr (coeffAlgEquiv hφ) (AlgEquiv.refl : A ≃ₐ[k] A)).trans
      (Algebra.TensorProduct.lid k A)).toRingEquiv

@[simp]
theorem untwistEquiv_mk (hφ : Function.Bijective φ) (a : A) : untwistEquiv A hφ (mk φ A a) = a := by
  simp [untwistEquiv]

@[simp]
theorem untwistEquiv_symm_apply (hφ : Function.Bijective φ) (a : A) :
    (untwistEquiv A hφ).symm a = mk φ A a :=
  (untwistEquiv A hφ).symm_apply_eq.2 (untwistEquiv_mk A hφ a).symm

@[simp]
theorem mk_untwistEquiv (hφ : Function.Bijective φ) (x : AlgebraTwist φ A) :
    mk φ A (untwistEquiv A hφ x) = x := by
  rw [← untwistEquiv_symm_apply A hφ, RingEquiv.symm_apply_apply]

/-- For bijective `φ`, the tautological map `A → A^(φ)` is bijective. -/
theorem mk_bijective (hφ : Function.Bijective φ) : Function.Bijective (mk φ A) :=
  funext (untwistEquiv_symm_apply A hφ) ▸ (untwistEquiv A hφ).symm.bijective

/-- In the same-vector model of the twist, the scalar `λ` acts on `A` as `φ⁻¹ λ`. -/
@[simp]
theorem untwistEquiv_smul (hφ : Function.Bijective φ) (μ : k) (x : AlgebraTwist φ A) :
    untwistEquiv A hφ (μ • x) = (RingEquiv.ofBijective φ hφ).symm μ • untwistEquiv A hφ x := by
  obtain ⟨a, rfl⟩ := (mk_bijective A hφ).surjective x
  conv_lhs => rw [← (RingEquiv.ofBijective φ hφ).apply_symm_apply μ, RingEquiv.ofBijective_apply,
    ← mk_smul]
  rw [untwistEquiv_mk, untwistEquiv_mk]

end Bijective

section Self

/-- The twist of `k` along `φ` is `k`, by `μ ⊗ a ↦ μ * φ a`. Under this isomorphism the
tautological map `k → k^(φ)` is `φ` (`TauCeti.AlgebraTwist.selfEquiv_mk`). -/
noncomputable def selfEquiv : AlgebraTwist φ k ≃ₐ[k] k :=
  AlgEquiv.ofAlgHom (lift φ k φ fun _ ↦ rfl) (Algebra.ofId k _) (Algebra.ext_id _ _ _)
    (algHom_ext φ k fun a ↦ by simp [Algebra.ofId_apply, ← mk_algebraMap])

@[simp]
theorem selfEquiv_mk (a : k) : selfEquiv φ (mk φ k a) = φ a :=
  lift_mk φ k φ (fun _ ↦ rfl) a

@[simp]
theorem selfEquiv_symm_apply (μ : k) :
    (selfEquiv φ).symm μ = algebraMap k (AlgebraTwist φ k) μ :=
  (rfl)

@[simp]
theorem algebraMap_selfEquiv (x : AlgebraTwist φ k) : algebraMap k _ (selfEquiv φ x) = x := by
  rw [← selfEquiv_symm_apply, AlgEquiv.symm_apply_apply]

/-- The twist along the identity is the algebra itself, by `λ ⊗ a ↦ λ • a`: the tautological map
becomes the identity (`TauCeti.AlgebraTwist.idEquiv_mk`). -/
noncomputable def idEquiv : AlgebraTwist (RingHom.id k) A ≃ₐ[k] A :=
  AlgEquiv.ofAlgHom (lift (RingHom.id k) A (RingHom.id A) fun _ ↦ rfl)
    { mk (RingHom.id k) A with commutes' := fun μ ↦ mk_algebraMap (RingHom.id k) A μ }
    (AlgHom.ext fun a ↦ lift_mk (RingHom.id k) A (RingHom.id A) (fun _ ↦ rfl) a)
    (algHom_ext _ _ fun a ↦ by simp)

@[simp]
theorem idEquiv_mk (a : A) : idEquiv A (mk (RingHom.id k) A a) = a :=
  lift_mk (RingHom.id k) A (RingHom.id A) (fun _ ↦ rfl) a

@[simp]
theorem idEquiv_symm_apply (a : A) : (idEquiv A).symm a = mk (RingHom.id k) A a :=
  (rfl)

@[simp]
theorem mk_idEquiv (x : AlgebraTwist (RingHom.id k) A) : mk (RingHom.id k) A (idEquiv A x) = x := by
  rw [← idEquiv_symm_apply, AlgEquiv.symm_apply_apply]

end Self

section Form

variable {R : Type*} [CommSemiring R] [Algebra R k] (ψ : k →ₐ[R] k) (A₀ : Type*) [CommSemiring A₀]
  [Algebra R A₀]

/-- The inverse of `TauCeti.AlgebraTwist.formEquiv`: the `k`-algebra homomorphism
`k ⊗[R] A₀ → (k ⊗[R] A₀)^(ψ)` sending `λ ⊗ a` to `λ • mk (1 ⊗ a)`. -/
private def formEquivInv : k ⊗[R] A₀ →ₐ[k] AlgebraTwist (ψ : k →+* k) (k ⊗[R] A₀) :=
  letI : Algebra R (AlgebraTwist (ψ : k →+* k) (k ⊗[R] A₀)) :=
    ((algebraMap k _).comp (algebraMap R k)).toAlgebra
  haveI : IsScalarTower R k (AlgebraTwist (ψ : k →+* k) (k ⊗[R] A₀)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  AlgHom.liftEquiv R k A₀ _
    { (mk (ψ : k →+* k) (k ⊗[R] A₀)).comp
        (Algebra.TensorProduct.includeRight : A₀ →ₐ[R] k ⊗[R] A₀).toRingHom with
      commutes' := fun r ↦ by
        -- By the scalar tower `R → k → A^(ψ)` above, `r` acts on the twist through `k`, where
        -- `algebraMap R k r` is fixed by `ψ`.
        simpa [IsScalarTower.algebraMap_apply R k (AlgebraTwist (ψ : k →+* k) (k ⊗[R] A₀)),
          Algebra.TensorProduct.algebraMap_apply] using
          mk_algebraMap (ψ : k →+* k) (k ⊗[R] A₀) (algebraMap R k r) }

private theorem formEquivInv_tmul (μ : k) (a : A₀) :
    formEquivInv ψ A₀ (μ ⊗ₜ a) = μ • mk (ψ : k →+* k) (k ⊗[R] A₀) (1 ⊗ₜ a) := by
  simp [formEquivInv]

/-- **Identifying the twist through a form.** For an `R`-algebra endomorphism `ψ` of `k` and an
`R`-algebra `A₀`, the twist of `k ⊗[R] A₀` along `ψ` is `k ⊗[R] A₀` itself, the tautological map
becoming `ψ ⊗ id` (`TauCeti.AlgebraTwist.formEquiv_mk`). -/
noncomputable def formEquiv : AlgebraTwist (ψ : k →+* k) (k ⊗[R] A₀) ≃ₐ[k] k ⊗[R] A₀ :=
  AlgEquiv.ofAlgHom
    (lift (ψ : k →+* k) (k ⊗[R] A₀) (Algebra.TensorProduct.map ψ (AlgHom.id R A₀)).toRingHom
      fun _ ↦ by simp [Algebra.TensorProduct.algebraMap_apply])
    (formEquivInv ψ A₀)
    (Algebra.TensorProduct.ext_ring (AlgHom.ext fun a ↦ by
      simp [formEquivInv_tmul]))
    (algHom_ext _ _ fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul μ a =>
        rw [show μ ⊗ₜ[R] a = μ • (1 : k) ⊗ₜ[R] a by simp [smul_tmul'], mk_smul]
        simp [formEquivInv_tmul]
      | add x y hx hy => simp_all)

@[simp]
theorem formEquiv_mk (x : k ⊗[R] A₀) :
    formEquiv ψ A₀ (mk (ψ : k →+* k) (k ⊗[R] A₀) x) =
      Algebra.TensorProduct.map ψ (AlgHom.id R A₀) x := by
  simp [formEquiv]

@[simp]
theorem formEquiv_symm_tmul (μ : k) (a : A₀) :
    (formEquiv ψ A₀).symm (μ ⊗ₜ a) = μ • mk (ψ : k →+* k) (k ⊗[R] A₀) (1 ⊗ₜ a) := by
  rw [AlgEquiv.symm_apply_eq, map_smul, formEquiv_mk]
  simp [smul_tmul']

variable {ψ A₀} (f : k ⊗[R] A₀ →+* B)
  (hf : ∀ μ, f (algebraMap k (k ⊗[R] A₀) μ) = algebraMap k B ((ψ : k →+* k) μ))

/-- The **linearization** along the form `A₀` of a `ψ`-semilinear ring homomorphism
`f : k ⊗[R] A₀ →+* B`: the unique `k`-algebra homomorphism `L` with `L ∘ (ψ ⊗ id) = f`
(`TauCeti.AlgebraTwist.eq_linearize_iff`). When `ψ` is invertible, `L = f ∘ (ψ⁻¹ ⊗ id)`
(`TauCeti.AlgebraTwist.linearize_apply_of_algEquiv`). -/
noncomputable def linearize : k ⊗[R] A₀ →ₐ[k] B :=
  (lift (ψ : k →+* k) (k ⊗[R] A₀) f hf).comp (formEquiv ψ A₀).symm.toAlgHom

private theorem linearize_eq_lift (x : k ⊗[R] A₀) :
    linearize f hf x = lift (ψ : k →+* k) (k ⊗[R] A₀) f hf ((formEquiv ψ A₀).symm x) :=
  (rfl)

@[simp]
theorem linearize_tmul (μ : k) (a : A₀) : linearize f hf (μ ⊗ₜ a) = μ • f (1 ⊗ₜ a) := by
  simp [linearize_eq_lift]

/-- The linearization recovers `f` after the semilinear endomorphism `ψ ⊗ id` of the form. -/
@[simp]
theorem linearize_map (x : k ⊗[R] A₀) :
    linearize f hf (Algebra.TensorProduct.map ψ (AlgHom.id R A₀) x) = f x := by
  rw [← formEquiv_mk, linearize_eq_lift, AlgEquiv.symm_apply_apply, lift_mk]

/-- The linearization is the only `k`-algebra homomorphism recovering `f` after `ψ ⊗ id`. -/
theorem eq_linearize_iff (L : k ⊗[R] A₀ →ₐ[k] B) :
    L = linearize f hf ↔ ∀ x, L (Algebra.TensorProduct.map ψ (AlgHom.id R A₀) x) = f x :=
  ⟨fun h ↦ h ▸ linearize_map f hf, fun h ↦ AlgHom.toRingHom_injective <|
    Algebra.TensorProduct.ringHom_ext (RingHom.ext fun μ ↦ by
      simpa [Algebra.TensorProduct.algebraMap_apply] using
        (L.commutes μ).trans ((linearize f hf).commutes μ).symm)
      (RingHom.ext fun a ↦ by simpa using h (1 ⊗ₜ a))⟩

/-- For an invertible `ψ`, the linearization of `f` is `f ∘ (ψ⁻¹ ⊗ id)`: the inverse of `ψ` is
applied on the source. -/
theorem linearize_apply_of_algEquiv {e : k ≃ₐ[R] k} {f : k ⊗[R] A₀ →+* B}
    (hf : ∀ μ, f (algebraMap k (k ⊗[R] A₀) μ) = algebraMap k B (((e : k →ₐ[R] k) : k →+* k) μ))
    (x : k ⊗[R] A₀) :
    linearize f hf x = f (Algebra.TensorProduct.map (e.symm : k →ₐ[R] k) (AlgHom.id R A₀) x) := by
  rw [← linearize_map f hf, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
  simp

/-- Linearization is natural in the form: precomposing `f` with `id ⊗ g` for an `R`-algebra
homomorphism `g : A₀' →ₐ[R] A₀` precomposes its linearization with `id ⊗ g`. -/
theorem linearize_comp_map {A₀' : Type*} [CommSemiring A₀'] [Algebra R A₀'] (g : A₀' →ₐ[R] A₀) :
    linearize (ψ := ψ) (f.comp (Algebra.TensorProduct.map (AlgHom.id k k) g).toRingHom)
        (fun μ ↦ by simpa [Algebra.TensorProduct.algebraMap_apply] using hf μ) =
      (linearize f hf).comp (Algebra.TensorProduct.map (AlgHom.id k k) g) :=
  AlgHom.toRingHom_injective <| Algebra.TensorProduct.ringHom_ext
    (RingHom.ext fun μ ↦ by simp) (RingHom.ext fun a ↦ by simp)

end Form

section ModuleTwist

/-- Additively, the module twist is `e ⊗ id` for the identification `e : Coeff φ ≃ₗ[k] k` of
`k`-modules through `φ`. -/
private def moduleTwistAddEquiv : AlgebraTwist φ A ≃+ TensorAlong φ A :=
  (tensorEquiv φ A).symm.toAddEquiv.trans
    (letI := φ.toAlgebra
    -- `k` acts on the left factor `k` through `φ`, as in `TensorAlong φ A`, not by
    -- multiplication.
    letI : Module k k := Algebra.toModule
    (LinearEquiv.rTensor A
      ((Coeff.ringEquiv φ).symm.toAddEquiv.toLinearEquiv fun μ c ↦ by
        rw [RingEquiv.toAddEquiv_eq_coe, RingEquiv.coe_toAddEquiv, Coeff.ringEquiv_symm_apply,
          Coeff.ringEquiv_symm_apply, Coeff.val_smul, RingHom.smul_toAlgebra]) :
        Coeff φ ⊗[k] A ≃ₗ[k] _).toAddEquiv)

private theorem moduleTwistAddEquiv_tensorEquiv_tmul (c : Coeff φ) (a : A) :
    moduleTwistAddEquiv φ A (tensorEquiv φ A (c ⊗ₜ a)) = TensorAlong.tmul c.val a := by
  rw [TensorAlong.tmul_def, ← Coeff.ringEquiv_symm_apply]
  let := φ.toAlgebra
  let : Module k k := Algebra.toModule
  -- `tensorEquiv` is the identity, so this is `LinearEquiv.rTensor_tmul` for `e ⊗ id`.
  exact LinearEquiv.rTensor_tmul _ _ _ _

/-- The `k`-module underlying the twist `A^(φ)` of a commutative `k`-algebra `A` is the extension
of scalars `k ⊗[k, φ] A` of the `k`-module `A` along `φ`, the two tautological maps agreeing
(`TauCeti.AlgebraTwist.moduleTwistEquiv_mk`). Additively it is `e ⊗ id` for the identification
`e : Coeff φ ≃ₗ[k] k` of `k`-modules through `φ`. -/
def moduleTwistEquiv : AlgebraTwist φ A ≃ₗ[k] TensorAlong φ A :=
  (moduleTwistAddEquiv φ A).toLinearEquiv fun ν x ↦ by
    induction x using induction_on with
    | smul_mk μ a =>
      rw [smul_smul, smul_mk_eq_tensorEquiv, smul_mk_eq_tensorEquiv,
        moduleTwistAddEquiv_tensorEquiv_tmul, moduleTwistAddEquiv_tensorEquiv_tmul,
        TensorAlong.smul_tmul', smul_eq_mul]
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

/-- On the tensor product `Coeff φ ⊗[k] A` underlying the twist, `moduleTwistEquiv` is
`c ⊗ a ↦ c ⊗ a`, reading the coefficient `c` as a scalar of `k`. -/
theorem moduleTwistEquiv_tensorEquiv_tmul (c : Coeff φ) (a : A) :
    moduleTwistEquiv φ A (tensorEquiv φ A (c ⊗ₜ a)) = TensorAlong.tmul c.val a := by
  rw [moduleTwistEquiv, AddEquiv.coe_toLinearEquiv, moduleTwistAddEquiv_tensorEquiv_tmul]

@[simp]
theorem moduleTwistEquiv_mk (a : A) :
    moduleTwistEquiv φ A (mk φ A a) = TensorAlong.includeRight φ A a := by
  rw [mk_apply, moduleTwistEquiv_tensorEquiv_tmul, Coeff.val_one, TensorAlong.includeRight_apply]

@[simp]
theorem moduleTwistEquiv_symm_tmul (μ : k) (a : A) :
    (moduleTwistEquiv φ A).symm (TensorAlong.tmul μ a) = μ • mk φ A a := by
  rw [LinearEquiv.symm_apply_eq, map_smul, moduleTwistEquiv_mk, TensorAlong.includeRight_apply,
    TensorAlong.smul_tmul', smul_eq_mul, mul_one]

end ModuleTwist

end AlgebraTwist

end TauCeti
