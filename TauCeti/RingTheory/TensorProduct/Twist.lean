/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Twisting modules and algebras along an endomorphism of the scalars

Let `k` be a commutative semiring, `φ : k →+* k` a ring endomorphism and `A` a commutative
`k`-algebra. The *twist* `A^(φ)` of `A` along `φ` is the scalar extension `k ⊗_{k,φ} A`, in which
`k` is regarded as a `k`-algebra through `φ`, so that the balancing relation reads
`μ ⊗ (λ • a) = (φ λ * μ) ⊗ a`. It is a commutative `k`-algebra through its left factor. For a
perfect ring `k` of characteristic `p` and `φ` its Frobenius `λ ↦ λ ^ p`, this is the Frobenius
twist `A^(p)` of `A`.

The tautological map `a ↦ 1 ⊗ a`, `TauCeti.AlgebraTwist.mk`, is `φ`-semilinear:
`mk (λ • a) = φ λ • mk a`. It is universal among `φ`-semilinear ring homomorphisms out of `A`:
these correspond to the `k`-algebra homomorphisms out of `A^(φ)`
(`TauCeti.AlgebraTwist.liftEquiv`). The twist is functorial in `k`-algebra homomorphisms.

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

The same scalar extension of a `k`-module `W` is its twist `W^(φ) = k ⊗_{k,φ} W`,
`TauCeti.ModuleTwist φ W`, a `k`-module through its left factor. Its tautological map
`TauCeti.ModuleTwist.mk` is `φ`-semilinear and universal among `φ`-semilinear maps out of `W`
(`TauCeti.ModuleTwist.liftEquiv`), and the twist is functorial in `k`-linear maps. A basis `b` of
`W` twists to the basis `mk ∘ b` of `W^(φ)`, so twisting preserves freeness and rank; it also
preserves finite generation. For bijective `φ`, the twist is `W` with `λ` acting as `φ⁻¹ λ`
(`TauCeti.ModuleTwist.untwistEquiv_smul`), and `k^(φ) = k` by `μ ⊗ a ↦ μ * φ a`. For a commutative
`k`-algebra `A`, the `k`-module underlying `A^(φ)` is the twist of the `k`-module `A`
(`TauCeti.AlgebraTwist.moduleTwistEquiv`). For the Frobenius of a perfect field `k` of
characteristic `p`, this is the Frobenius twist `W^(p)` of a `k`-vector space, of the same
dimension as `W` (`TauCeti.ModuleTwist.finrank_eq`).

This is the algebraic counterpart of the Frobenius twist of a scheme over a base of characteristic
`p`, `TauCeti.AlgebraicGeometry.Frobenius.Twist`, there a pullback along the absolute Frobenius of
the base; here the twist is along an arbitrary endomorphism of the coefficients, with its
universal property for semilinear maps.

## Main definitions

* `TauCeti.AlgebraTwist φ A`: the twist `k ⊗_{k,φ} A` of the `k`-algebra `A` along `φ`.
* `TauCeti.AlgebraTwist.mk`: the tautological `φ`-semilinear map `A →+* A^(φ)`.
* `TauCeti.AlgebraTwist.tensorEquiv`: the twist as the tensor product `Coeff φ ⊗[k] A`, as rings.
* `TauCeti.AlgebraTwist.lift`, `TauCeti.AlgebraTwist.liftEquiv`: the `k`-algebra homomorphism
  `A^(φ) →ₐ[k] B` induced by a `φ`-semilinear ring homomorphism `A →+* B`, and the resulting
  equivalence.
* `TauCeti.AlgebraTwist.map`: functoriality in `k`-algebra homomorphisms.
* `TauCeti.AlgebraTwist.untwistEquiv`: for bijective `φ`, the ring isomorphism `A^(φ) ≃+* A`.
* `TauCeti.AlgebraTwist.selfEquiv`: the `k`-algebra isomorphism `k^(φ) ≃ₐ[k] k`.
* `TauCeti.AlgebraTwist.formEquiv`: for an `R`-algebra endomorphism `ψ` of `k`, the
  `k`-algebra isomorphism `(k ⊗[R] A₀)^(ψ) ≃ₐ[k] k ⊗[R] A₀` induced by `ψ ⊗ id`.
* `TauCeti.AlgebraTwist.linearize`: the linearization along the form `A₀` of a `ψ`-semilinear
  ring homomorphism out of `k ⊗[R] A₀`.
* `TauCeti.ModuleTwist φ W`: the twist `k ⊗_{k,φ} W` of the `k`-module `W` along `φ`, with the
  tautological `φ`-semilinear map `TauCeti.ModuleTwist.mk`.
* `TauCeti.ModuleTwist.lift`, `TauCeti.ModuleTwist.liftEquiv`: the `k`-linear map
  `W^(φ) →ₗ[k] V` induced by a `φ`-semilinear map `W →ₛₗ[φ] V`, and the resulting `k`-linear
  equivalence.
* `TauCeti.ModuleTwist.map`: functoriality in `k`-linear maps.
* `TauCeti.ModuleTwist.basis`: the twist `mk ∘ b` of a basis `b`.
* `TauCeti.ModuleTwist.untwistEquiv`: for bijective `φ`, the additive isomorphism `W^(φ) ≃+ W`.
* `TauCeti.ModuleTwist.selfEquiv`: the `k`-linear isomorphism `k^(φ) ≃ₗ[k] k`.
* `TauCeti.AlgebraTwist.moduleTwistEquiv`: the `k`-module underlying `A^(φ)` is the twist of `A`.

## Main results

* `TauCeti.AlgebraTwist.mk_smul`: the balancing relation `mk (λ • a) = φ λ • mk a`.
* `TauCeti.AlgebraTwist.algHom_ext`: `k`-algebra homomorphisms out of `A^(φ)` are determined by
  their composites with `mk`.
* `TauCeti.AlgebraTwist.mk_bijective`: for bijective `φ`, the tautological map is bijective.
* `TauCeti.AlgebraTwist.linearize_map`, `TauCeti.AlgebraTwist.eq_linearize_iff`: the
  linearization `L` is the unique `k`-algebra homomorphism with `L ∘ (ψ ⊗ id) = f`.
* `TauCeti.AlgebraTwist.linearize_apply_of_algEquiv`: for invertible `ψ`, `L = f ∘ (ψ⁻¹ ⊗ id)`.
* `TauCeti.ModuleTwist.linearMap_ext`: `k`-linear maps out of `W^(φ)` are determined by their
  composites with `mk`.
* `TauCeti.ModuleTwist.rank_eq`, `TauCeti.ModuleTwist.finrank_eq`: the twist of a free module
  has the same rank.
* `TauCeti.ModuleTwist.untwistEquiv_smul`: for bijective `φ`, in the same-vector model of the
  twist the scalar `λ` acts as `φ⁻¹ λ`.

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

private theorem algebraMap_apply (μ : k) :
    algebraMap k (AlgebraTwist φ A) μ = tensorEquiv φ A (Coeff.of μ ⊗ₜ 1) :=
  (rfl)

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

section liftAux

variable {B : Type*} [Semiring B] (g : k →+* B) (hg : ∀ μ b, Commute (g μ) b) (f : A →+* B)
  (h : ∀ μ, f (algebraMap k A μ) = g (φ μ))

/-- The ring homomorphism out of the twist given by a ring homomorphism `g` with central values on
the coefficients and a ring homomorphism `f` on `A` that agree on `k`, in the sense that
`f λ = g (φ λ)`. -/
private def liftAux : AlgebraTwist φ A →+* B :=
  letI : Algebra k B := (g.comp φ).toAlgebra' fun μ ↦ hg (φ μ)
  (Algebra.TensorProduct.lift (S := k)
    ({ g.comp ((Coeff.ringEquiv φ).symm : Coeff φ →+* k) with
        commutes' := fun μ ↦ by
          -- The local `k`-algebra structure on `B` is `g ∘ φ`.
          simpa using (RingHom.congr_fun (RingHom.algebraMap_toAlgebra' (g.comp φ) _) μ).symm } :
      Coeff φ →ₐ[k] B)
    ({ f with commutes' := h } : A →ₐ[k] B) fun _ _ ↦ hg _ _).toRingHom.comp
    ((tensorEquiv φ A).symm : AlgebraTwist φ A →+* Coeff φ ⊗[k] A)

private theorem liftAux_tensorEquiv_tmul (c : Coeff φ) (a : A) :
    liftAux φ A g hg f h (tensorEquiv φ A (c ⊗ₜ a)) = g c.val * f a := by
  simp [liftAux, -tensorEquiv_tmul]

private theorem liftAux_smul_mk (μ : k) (a : A) :
    liftAux φ A g hg f h (μ • mk φ A a) = g μ * f a := by
  rw [smul_mk_eq_tensorEquiv, liftAux_tensorEquiv_tmul]

private theorem liftAux_mk (a : A) : liftAux φ A g hg f h (mk φ A a) = f a := by
  simpa using liftAux_smul_mk φ A g hg f h 1 a

private theorem liftAux_algebraMap (μ : k) :
    liftAux φ A g hg f h (algebraMap k (AlgebraTwist φ A) μ) = g μ := by
  rw [Algebra.algebraMap_eq_smul_one, ← map_one (mk φ A), liftAux_smul_mk, map_one, mul_one]

end liftAux

variable {B : Type*} [Semiring B] [Algebra k B]

/-- The `k`-algebra homomorphism `A^(φ) →ₐ[k] B` induced by a `φ`-semilinear ring homomorphism
`f : A →+* B`, sending `λ ⊗ a` to `λ • f a`. -/
def lift (f : A →+* B) (hf : ∀ μ, f (algebraMap k A μ) = algebraMap k B (φ μ)) :
    AlgebraTwist φ A →ₐ[k] B :=
  { liftAux φ A (algebraMap k B) Algebra.commutes f hf with
    commutes' := liftAux_algebraMap φ A (algebraMap k B) Algebra.commutes f hf }

@[simp]
theorem lift_mk (f : A →+* B) (hf : ∀ μ, f (algebraMap k A μ) = algebraMap k B (φ μ)) (a : A) :
    lift φ A f hf (mk φ A a) = f a :=
  liftAux_mk φ A _ Algebra.commutes f hf a

/-- **The universal property of the twist.** The `φ`-semilinear ring homomorphisms `A →+* B`
correspond to the `k`-algebra homomorphisms `A^(φ) →ₐ[k] B`, by composition with the tautological
map. -/
def liftEquiv :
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
def map (g : A →ₐ[k] A') : AlgebraTwist φ A →ₐ[k] AlgebraTwist φ A' :=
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

end map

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
def selfEquiv : AlgebraTwist φ k ≃ₐ[k] k :=
  AlgEquiv.ofAlgHom (lift φ k φ fun _ ↦ rfl) (Algebra.ofId k _) (Algebra.ext_id _ _ _)
    (algHom_ext φ k fun a ↦ by simp [Algebra.ofId_apply, ← mk_algebraMap])

@[simp]
theorem selfEquiv_mk (a : k) : selfEquiv φ (mk φ k a) = φ a :=
  lift_mk φ k _ _ a

@[simp]
theorem selfEquiv_symm_apply (μ : k) :
    (selfEquiv φ).symm μ = algebraMap k (AlgebraTwist φ k) μ :=
  (rfl)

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
      Algebra.TensorProduct.map ψ (AlgHom.id R A₀) x :=
  lift_mk _ _ _ _ x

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

end AlgebraTwist

/-! ### The twist of a module -/

section ModuleTwist

open AlgebraTwist (Coeff)

variable (W : Type*) [AddCommMonoid W] [Module k W]

/-- The twist `W^(φ) = k ⊗_{k,φ} W` of a `k`-module `W` along a ring endomorphism `φ` of `k`: the
scalar extension of `W` along `φ`, a `k`-module through its left factor. For the Frobenius of a
perfect ring of characteristic `p`, this is the Frobenius twist `W^(p)` of `W`. -/
@[expose]
def ModuleTwist : Type _ :=
  Coeff φ ⊗[k] W

namespace ModuleTwist

instance : AddCommMonoid (ModuleTwist φ W) :=
  inferInstanceAs (AddCommMonoid (Coeff φ ⊗[k] W))

/-- The twist is a `k`-module through its left factor `Coeff φ`, on which `k` acts by
multiplication, not through `φ`. -/
instance : Module k (ModuleTwist φ W) :=
  Module.compHom (Coeff φ ⊗[k] W) (Coeff.ringEquiv φ : k →+* Coeff φ)

/-- The twist as the tensor product `Coeff φ ⊗[k] W` it is defined to be, as additive monoids.
This is not `k`-linear: the tensor product is a `k`-module through `φ`. -/
def tensorEquiv : Coeff φ ⊗[k] W ≃+ ModuleTwist φ W :=
  AddEquiv.refl _

/-- The scalar `λ` acts on the twist as the coefficient `λ` acts on the left factor. -/
private theorem smul_tensorEquiv (μ : k) (x : Coeff φ ⊗[k] W) :
    μ • tensorEquiv φ W x = tensorEquiv φ W ((Coeff.of μ : Coeff φ) • x) :=
  (rfl)

private theorem smul_tensorEquiv_one_tmul (μ : k) (w : W) :
    μ • tensorEquiv φ W (1 ⊗ₜ w) = tensorEquiv φ W (Coeff.of μ ⊗ₜ w) := by
  rw [smul_tensorEquiv, smul_tmul', smul_eq_mul, mul_one]

private theorem tensorEquiv_symm_smul (μ : k) (x : ModuleTwist φ W) :
    (tensorEquiv φ W).symm (μ • x) = (Coeff.of μ : Coeff φ) • (tensorEquiv φ W).symm x :=
  (rfl)

/-- The tautological map `w ↦ 1 ⊗ w` from `W` to its twist. It is `φ`-semilinear:
`mk (λ • w) = φ λ • mk w`. -/
def mk : W →ₛₗ[φ] ModuleTwist φ W where
  toFun w := tensorEquiv φ W (1 ⊗ₜ w)
  map_add' w w' := by rw [tmul_add, map_add]
  map_smul' μ w := by
    rw [smul_tensorEquiv_one_tmul, ← smul_tmul, ← Algebra.algebraMap_eq_smul_one,
      Coeff.algebraMap_apply]

@[simp]
theorem tensorEquiv_symm_mk (w : W) : (tensorEquiv φ W).symm (mk φ W w) = 1 ⊗ₜ w :=
  (rfl)

/-- The element `λ • mk w` of the twist is `λ ⊗ w`. -/
theorem smul_mk_eq_tensorEquiv (μ : k) (w : W) :
    μ • mk φ W w = tensorEquiv φ W (Coeff.of μ ⊗ₜ w) :=
  smul_tensorEquiv_one_tmul φ W μ w

@[simp]
theorem tensorEquiv_tmul (c : Coeff φ) (w : W) :
    tensorEquiv φ W (c ⊗ₜ w) = c.val • mk φ W w := by
  rw [smul_mk_eq_tensorEquiv, Coeff.of_val]

/-- Induction on the twist: every element is a finite sum of elements `λ • mk w`. -/
@[elab_as_elim]
theorem induction_on {motive : ModuleTwist φ W → Prop} (x : ModuleTwist φ W)
    (smul_mk : ∀ (μ : k) (w : W), motive (μ • mk φ W w))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  obtain ⟨x, rfl⟩ := (tensorEquiv φ W).surjective x
  induction x using TensorProduct.inductionOn with
  | tmul c w =>
    rw [tensorEquiv_tmul]
    exact smul_mk _ w
  | add x y hx hy => simpa using add _ _ hx hy

variable {V : Type*} [AddCommMonoid V] [Module k V]

/-- `k`-linear maps out of the twist are determined by their composites with the tautological
map. -/
@[ext]
theorem linearMap_ext {f g : ModuleTwist φ W →ₗ[k] V} (h : ∀ w, f (mk φ W w) = g (mk φ W w)) :
    f = g := by
  ext x
  induction x using induction_on with
  | smul_mk μ w => simp [h]
  | add x y hx hy => simp [hx, hy]

/-- A `φ`-semilinear map `W →ₛₗ[φ] V`, as a semilinear map along the composite
`Coeff φ → k` of `k → Coeff φ` through which `k` acts on `Coeff φ`. -/
private def liftAux (f : W →ₛₗ[φ] V) :
    W →ₛₗ[((Coeff.ringEquiv φ).symm : Coeff φ →+* k).comp (algebraMap k (Coeff φ))] V where
  toFun := f
  map_add' := f.map_add
  map_smul' μ w := by simp

/-- The `k`-linear map `W^(φ) →ₗ[k] V` induced by a `φ`-semilinear map `f : W →ₛₗ[φ] V`,
sending `λ ⊗ w` to `λ • f w`. -/
def lift (f : W →ₛₗ[φ] V) : ModuleTwist φ W →ₗ[k] V where
  toFun x := (liftAux φ W f).liftBaseChangeSemilinear ((tensorEquiv φ W).symm x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' μ x := (liftAux φ W f).liftBaseChangeSemilinear.map_smulₛₗ (Coeff.of μ) _

@[simp]
theorem lift_mk (f : W →ₛₗ[φ] V) (w : W) : lift φ W f (mk φ W w) = f w := by
  simp [lift, liftAux]

/-- **The universal property of the twist.** The `φ`-semilinear maps `W →ₛₗ[φ] V` correspond to
the `k`-linear maps `W^(φ) →ₗ[k] V`, by composition with the tautological map. -/
def liftEquiv : (W →ₛₗ[φ] V) ≃ₗ[k] (ModuleTwist φ W →ₗ[k] V) where
  toFun := lift φ W
  map_add' f g := linearMap_ext φ W fun w ↦ by simp
  map_smul' μ f := linearMap_ext φ W fun w ↦ by simp
  invFun F := F.comp (mk φ W)
  left_inv f := LinearMap.ext fun w ↦ lift_mk φ W f w
  right_inv F := linearMap_ext φ W fun w ↦ lift_mk φ W _ w

@[simp]
theorem liftEquiv_apply (f : W →ₛₗ[φ] V) : liftEquiv φ W f = lift φ W f :=
  (rfl)

@[simp]
theorem liftEquiv_symm_apply (F : ModuleTwist φ W →ₗ[k] V) :
    (liftEquiv φ W).symm F = F.comp (mk φ W) :=
  (rfl)

section map

variable {W} {W' W'' : Type*} [AddCommMonoid W'] [Module k W'] [AddCommMonoid W''] [Module k W'']

/-- The twist is functorial: a `k`-linear map `W →ₗ[k] W'` induces `W^(φ) →ₗ[k] W'^(φ)`, sending
`λ ⊗ w` to `λ ⊗ g w`. -/
def map (g : W →ₗ[k] W') : ModuleTwist φ W →ₗ[k] ModuleTwist φ W' :=
  lift φ W ((mk φ W').comp g)

@[simp]
theorem map_mk (g : W →ₗ[k] W') (w : W) : map φ g (mk φ W w) = mk φ W' (g w) :=
  lift_mk φ W _ w

@[simp]
theorem map_id : map φ (LinearMap.id : W →ₗ[k] W) = LinearMap.id := by
  ext; simp

theorem map_comp (g : W →ₗ[k] W') (g' : W' →ₗ[k] W'') :
    map φ (g' ∘ₗ g) = map φ g' ∘ₗ map φ g := by
  ext; simp

end map

section AddCommGroup

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- The negation on the twist of an additive group: the negative of `λ ⊗ w` is `λ ⊗ (-w)`. -/
instance : Neg (ModuleTwist φ W) :=
  ⟨map φ (-LinearMap.id)⟩

private theorem neg_eq_map (x : ModuleTwist φ W) : -x = map φ (-LinearMap.id) x :=
  (rfl)

/-- The twist of an additive group is an additive group. -/
instance : AddCommGroup (ModuleTwist φ W) where
  zsmul := zsmulRec
  neg_add_cancel x := by
    rw [neg_eq_map]
    induction x using induction_on with
    | smul_mk μ w => rw [map_smul, map_mk, ← smul_add, ← map_add]; simp
    | add x y hx hy => rw [map_add, add_add_add_comm, hx, hy, add_zero]

end AddCommGroup

section Basis

variable {W} {ι : Type*}

/-- The twist of a basis: if `b` is a basis of `W`, the vectors `mk (b i)` form a basis of the
twist (`TauCeti.ModuleTwist.basis_apply`). -/
noncomputable def basis (b : Module.Basis ι k W) : Module.Basis ι k (ModuleTwist φ W) :=
  let b' := Algebra.TensorProduct.basis (Coeff φ) b
  .ofRepr
    { (tensorEquiv φ W).symm.trans <| b'.repr.toAddEquiv.trans <|
        Finsupp.mapRange.addEquiv (Coeff.ringEquiv φ).symm.toAddEquiv with
      map_smul' μ x := by
        ext i
        simp [tensorEquiv_symm_smul, smul_eq_mul] }

@[simp]
theorem basis_apply (b : Module.Basis ι k W) (i : ι) : basis φ b i = mk φ W (b i) := by
  rw [Module.Basis.apply_eq_iff]
  ext j
  simp [basis]

variable (W)

instance [Module.Free k W] : Module.Free k (ModuleTwist φ W) :=
  .of_basis (basis φ (Module.Free.chooseBasis k W))

/-- The twist of a finitely generated module is finitely generated. -/
instance [Module.Finite k W] : Module.Finite k (ModuleTwist φ W) := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' k W
  have := Module.Finite.of_basis (basis φ (Pi.basisFun k (Fin n)))
  refine .of_surjective (map φ g) fun x ↦ ?_
  induction x using induction_on with
  | smul_mk μ w =>
    obtain ⟨v, rfl⟩ := hg w
    exact ⟨μ • mk φ _ v, by simp⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ a b⟩

/-- The twist of a free module has the same rank. -/
theorem rank_eq [Module.Free k W] :
    Module.rank k (ModuleTwist φ W) = Cardinal.lift (Module.rank k W) := by
  let b := Module.Free.chooseBasis k W
  have h := ((basis φ b).equiv b (Equiv.refl _)).lift_rank_eq
  rwa [Cardinal.lift_id'.{u_3, u_1}, Cardinal.lift_umax.{u_3, u_1}] at h

/-- The twist of a free module has the same finite rank. -/
@[simp]
theorem finrank_eq [Module.Free k W] :
    Module.finrank k (ModuleTwist φ W) = Module.finrank k W :=
  let b := Module.Free.chooseBasis k W
  ((basis φ b).equiv b (Equiv.refl _)).finrank_eq

end Basis

section Bijective

variable {φ}

/-- For bijective `φ`, the twist is isomorphic to `W` as an additive monoid, inverting the
tautological map: `λ ⊗ w ↦ φ⁻¹ λ • w`. Under this isomorphism `λ` acts on `W` as `φ⁻¹ λ`
(`TauCeti.ModuleTwist.untwistEquiv_smul`). -/
noncomputable def untwistEquiv (hφ : Function.Bijective φ) : ModuleTwist φ W ≃+ W :=
  (tensorEquiv φ W).symm.trans
    ((TensorProduct.congr (AlgebraTwist.coeffAlgEquiv hφ).toLinearEquiv
      (LinearEquiv.refl k W)).trans (TensorProduct.lid k W)).toAddEquiv

@[simp]
theorem untwistEquiv_mk (hφ : Function.Bijective φ) (w : W) :
    untwistEquiv W hφ (mk φ W w) = w := by
  simp [untwistEquiv]

@[simp]
theorem untwistEquiv_symm_apply (hφ : Function.Bijective φ) (w : W) :
    (untwistEquiv W hφ).symm w = mk φ W w :=
  (untwistEquiv W hφ).symm_apply_eq.2 (untwistEquiv_mk W hφ w).symm

@[simp]
theorem mk_untwistEquiv (hφ : Function.Bijective φ) (x : ModuleTwist φ W) :
    mk φ W (untwistEquiv W hφ x) = x := by
  rw [← untwistEquiv_symm_apply W hφ, AddEquiv.symm_apply_apply]

/-- For bijective `φ`, the tautological map `W → W^(φ)` is bijective. -/
theorem mk_bijective (hφ : Function.Bijective φ) : Function.Bijective (mk φ W) :=
  funext (untwistEquiv_symm_apply W hφ) ▸ (untwistEquiv W hφ).symm.bijective

/-- In the same-vector model of the twist, the scalar `λ` acts on `W` as `φ⁻¹ λ`. -/
@[simp]
theorem untwistEquiv_smul (hφ : Function.Bijective φ) (μ : k) (x : ModuleTwist φ W) :
    untwistEquiv W hφ (μ • x) = (RingEquiv.ofBijective φ hφ).symm μ • untwistEquiv W hφ x := by
  obtain ⟨w, rfl⟩ := (mk_bijective W hφ).surjective x
  conv_lhs => rw [← (RingEquiv.ofBijective φ hφ).apply_symm_apply μ, RingEquiv.ofBijective_apply,
    ← LinearMap.map_smulₛₗ]
  rw [untwistEquiv_mk, untwistEquiv_mk]

end Bijective

section Self

/-- The twist of `k` along `φ` is `k`, by `μ ⊗ a ↦ μ * φ a`. Under this isomorphism the
tautological map `k → k^(φ)` is `φ` (`TauCeti.ModuleTwist.selfEquiv_mk`). -/
def selfEquiv : ModuleTwist φ k ≃ₗ[k] k :=
  LinearEquiv.ofLinearMap (lift φ k φ.toSemilinearMap) (LinearMap.toSpanSingleton k _ (mk φ k 1))
    (LinearMap.ext_ring (by simp))
    (linearMap_ext φ k fun a ↦ by simp [← LinearMap.map_smulₛₗ])

@[simp]
theorem selfEquiv_mk (a : k) : selfEquiv φ (mk φ k a) = φ a :=
  lift_mk φ k _ a

@[simp]
theorem selfEquiv_symm_apply (μ : k) : (selfEquiv φ).symm μ = μ • mk φ k 1 :=
  (rfl)

end Self

end ModuleTwist

/-- The twist of a commutative `k`-algebra `A` has the twist of the `k`-module `A` as its
underlying `k`-module, the two tautological maps agreeing
(`TauCeti.AlgebraTwist.moduleTwistEquiv_mk`). -/
def AlgebraTwist.moduleTwistEquiv : AlgebraTwist φ A ≃ₗ[k] ModuleTwist φ A where
  toAddEquiv := (AlgebraTwist.tensorEquiv φ A).toAddEquiv.symm.trans (ModuleTwist.tensorEquiv φ A)
  -- Both twists are `Coeff φ ⊗[k] A`, on which `k` acts through the left factor `Coeff φ`.
  map_smul' _ _ := rfl

@[simp]
theorem AlgebraTwist.moduleTwistEquiv_mk (a : A) :
    AlgebraTwist.moduleTwistEquiv φ A (AlgebraTwist.mk φ A a) = ModuleTwist.mk φ A a :=
  (rfl)

@[simp]
theorem AlgebraTwist.moduleTwistEquiv_symm_mk (a : A) :
    (AlgebraTwist.moduleTwistEquiv φ A).symm (ModuleTwist.mk φ A a) = AlgebraTwist.mk φ A a :=
  (rfl)

end ModuleTwist

end TauCeti
