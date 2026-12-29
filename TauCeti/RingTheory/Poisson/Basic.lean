/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Lie
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Derivation.Biderivation

/-!
# Poisson brackets on commutative algebras

A Poisson bracket on a commutative `R`-algebra `A` is an `R`-bilinear alternating map
`{·, ·} : A × A → A` which is a derivation in each argument and satisfies the Jacobi identity.
We bundle it as `TauCeti.PoissonBracket R A`, a derivation of `A` with values in the `A`-module
`Derivation R A A`. For `π : PoissonBracket R A` the derivation `π a` is `{a, ·}`, the Hamiltonian
derivation of `a`, and `π a b` is `{a, b}`.

The bracket is a term and not a class on `A`, since one algebra can carry several Poisson brackets,
for example the `R`-scalar multiples of a given one.

An alternating biderivation is determined by its values on algebra generators, and the Jacobi
identity can be checked there. This gives the constructor
`TauCeti.PoissonBracket.ofAdjoinEqTop`.

## Main definitions

* `TauCeti.PoissonBracket R A`: Poisson brackets on `A` over `R`.
* `TauCeti.PoissonBracket.ofBilinear`: a Poisson bracket from a bilinear map satisfying the usual
  axioms.
* `TauCeti.PoissonBracket.ofAdjoinEqTop`: a Poisson bracket from a biderivation satisfying the
  axioms on a set of generators.
* `TauCeti.PoissonBracket.IsPoissonHom π ρ f`: the algebra homomorphism `f` carries `π` to `ρ`.
* `TauCeti.PoissonBracket.congr`: transport of Poisson brackets along an isomorphism of algebras.

## Main results

* `TauCeti.PoissonBracket.map_apply`: `{a, b}` has Hamiltonian derivation `⁅π a, π b⁆`.
* `TauCeti.PoissonBracket.isPoissonHom_of_adjoin_eq_top`,
  `TauCeti.PoissonBracket.ext_of_adjoin_eq_top`: homomorphisms and equality are tested on
  generators.

## References

* J. Huebschmann, *Poisson cohomology and quantization*, J. Reine Angew. Math. 408 (1990), 57–113.
-/

public section

open Algebra

namespace TauCeti

/-- A **Poisson bracket** on a commutative `R`-algebra `A`: an alternating `R`-bilinear map
`A × A → A`, a derivation in each argument, that satisfies the Jacobi identity. It is bundled as
the derivation `a ↦ {a, ·}` of `A` with values in `Derivation R A A`. -/
structure PoissonBracket (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] extends
    Derivation R A (Derivation R A A) where
  /-- The bracket is alternating. -/
  apply_self' (a : A) : toDerivation a a = 0
  /-- The Jacobi identity: the Hamiltonian derivation of `{a, b}` is the commutator of those of
  `a` and `b`. -/
  map_apply' (a b : A) : toDerivation (toDerivation a b) = ⁅toDerivation a, toDerivation b⁆

namespace PoissonBracket

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

/-- A Poisson bracket is determined by its underlying derivation. -/
theorem toDerivation_injective :
    Function.Injective (toDerivation : PoissonBracket R A → Derivation R A (Derivation R A A))
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- A Poisson bracket `π` is applied as `π a b = {a, b}`. -/
instance : FunLike (PoissonBracket R A) A (Derivation R A A) where
  coe π := π.toDerivation
  coe_injective _ _ h := toDerivation_injective (DFunLike.coe_injective h)

instance : LinearMapClass (PoissonBracket R A) R A (Derivation R A A) where
  map_add π := map_add π.toDerivation
  map_smulₛₗ π := π.toDerivation.map_smul

/-- A Poisson bracket built from a derivation has the values of that derivation. -/
@[simp]
theorem coe_mk (δ : Derivation R A (Derivation R A A)) (hself : ∀ a, δ a a = 0)
    (hlie : ∀ a b, δ (δ a b) = ⁅δ a, δ b⁆) : ⇑(⟨δ, hself, hlie⟩ : PoissonBracket R A) = δ := (rfl)

/-- Two Poisson brackets are equal when they have the same values. -/
@[ext]
theorem ext {π ρ : PoissonBracket R A} (h : ∀ a b, π a b = ρ a b) : π = ρ :=
  DFunLike.ext _ _ fun a ↦ Derivation.ext (h a)

section Identities

variable (π : PoissonBracket R A)

/-- The underlying derivation of a Poisson bracket sends `a` to its Hamiltonian derivation. -/
@[simp]
theorem toDerivation_apply (a : A) : π.toDerivation a = π a := (rfl)

/-- A Poisson bracket is alternating. -/
@[simp]
theorem apply_self (a : A) : π a a = 0 := π.apply_self' a

/-- A Poisson bracket is skew-symmetric. -/
theorem apply_skew (a b : A) : -π b a = π a b := by
  have h := π.apply_self (a + b)
  simp only [map_add, add_apply, apply_self, zero_add, add_zero] at h
  exact (eq_neg_of_add_eq_zero_right h).symm

/-- Whether a bracket lies in an ideal, or in any other subset closed under negation, does not
depend on the order of its arguments. -/
theorem apply_mem_comm {S : Type*} [SetLike S A] [NegMemClass S A] {s : S} {a b : A} :
    π a b ∈ s ↔ π b a ∈ s := by
  rw [← π.apply_skew, neg_mem_iff]

/-- The Hamiltonian derivation of `{a, b}` is the commutator of the Hamiltonian derivations of `a`
and `b`. -/
theorem map_apply (a b : A) : π (π a b) = ⁅π a, π b⁆ := π.map_apply' a b

/-- The **Jacobi identity** in cyclic form. -/
theorem jacobi (a b c : A) : π a (π b c) + π b (π c a) + π c (π a b) = 0 := by
  rw [← π.apply_skew c (π a b), π.map_apply, Derivation.commutator_apply, ← π.apply_skew c a,
    map_neg]
  abel

/-- The Leibniz rule for the Hamiltonian derivation of a product. -/
@[simp]
theorem leibniz (a b : A) : π (a * b) = a • π b + b • π a := π.toDerivation.leibniz a b

/-- The Leibniz rule in the first argument. In the second argument it is `Derivation.leibniz`. -/
theorem mul_apply (a b c : A) : π (a * b) c = a * π b c + b * π a c := by
  simp

/-- The Hamiltonian derivation of a power. -/
@[simp]
theorem leibniz_pow (a : A) (n : ℕ) : π (a ^ n) = n • a ^ (n - 1) • π a :=
  π.toDerivation.leibniz_pow a n

/-- Constants are Casimir elements: they have zero Hamiltonian derivation. -/
@[simp]
theorem map_algebraMap (r : R) : π (algebraMap R A r) = 0 := π.toDerivation.map_algebraMap r

/-- The unit has zero Hamiltonian derivation. -/
@[simp]
theorem map_one_eq_zero : π 1 = 0 := π.toDerivation.map_one_eq_zero

/-- Natural numbers have zero Hamiltonian derivation. -/
@[simp]
theorem map_natCast (n : ℕ) : π (n : A) = 0 := π.toDerivation.map_natCast n

/-- Integers have zero Hamiltonian derivation. -/
@[simp]
theorem map_intCast (n : ℤ) : π (n : A) = 0 := π.toDerivation.map_intCast n

end Identities

/-- The zero Poisson bracket. -/
instance : Zero (PoissonBracket R A) where
  zero := { toDerivation := 0, apply_self' := by simp, map_apply' := by simp }

instance : Inhabited (PoissonBracket R A) := ⟨0⟩

/-- All values of the zero Poisson bracket vanish. -/
@[simp]
theorem zero_apply (a : A) : (0 : PoissonBracket R A) a = 0 := (rfl)

/-- The scalar multiple `r • π` of a Poisson bracket, with values `r • {a, b}`. -/
instance : SMul R (PoissonBracket R A) where
  smul r π :=
    { toDerivation := r • π.toDerivation
      apply_self' := by simp
      map_apply' a b := by simp [map_apply] }

/-- The Hamiltonian derivations of a scalar multiple of a Poisson bracket. -/
@[simp]
protected theorem smul_apply (r : R) (π : PoissonBracket R A) (a : A) : (r • π) a = r • π a := (rfl)

instance : MulActionWithZero R (PoissonBracket R A) :=
  toDerivation_injective.mulActionWithZero ⟨toDerivation, rfl⟩ fun _ _ ↦ rfl

/-! ### Constructors -/

section OfBilinear

variable (β : A →ₗ[R] A →ₗ[R] A) (hself : ∀ a, β a a = 0)
  (hmul : ∀ a b c, β a (b * c) = b * β a c + c * β a b)
  (hjacobi : ∀ a b c, β a (β b c) + β b (β c a) + β c (β a b) = 0)

/-- A Poisson bracket from an alternating bilinear map that satisfies the Leibniz rule in the second
argument and the Jacobi identity in cyclic form. -/
def ofBilinear : PoissonBracket R A where
  toDerivation := .mk'
    { toFun a := .mk' (β a) (hmul a)
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp } fun a b ↦ by
    ext c
    have h : ∀ x y, β x y = -β y x := fun x y ↦ (LinearMap.IsAlt.neg hself y x).symm
    simp [h _ c, hmul, add_comm]
  apply_self' := hself
  map_apply' a b := by
    ext c
    have h : ∀ x y, β x y = -β y x := fun x y ↦ (LinearMap.IsAlt.neg hself y x).symm
    have hj := hjacobi a b c
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.coe_mk',
      Derivation.commutator_apply]
    rw [h c (β a b), h c a, map_neg] at hj
    linear_combination -hj

/-- The values of `ofBilinear` are those of the bilinear map. -/
@[simp]
theorem ofBilinear_apply (a b : A) : ofBilinear β hself hmul hjacobi a b = β a b := (rfl)

end OfBilinear

section OfAdjoin

variable (δ : Derivation R A (Derivation R A A)) {s : Set A}

/-- A Poisson bracket from a derivation `δ : A → Derivation R A A`, that is, a biderivation
`(a, b) ↦ δ a b`, which is alternating and skew-symmetric on a set of `R`-algebra generators of `A`
and satisfies the Jacobi identity in cyclic form there. -/
def ofAdjoinEqTop (hs : adjoin R s = ⊤) (hself : ∀ a ∈ s, δ a a = 0)
    (hskew : ∀ a ∈ s, ∀ b ∈ s, δ a b + δ b a = 0)
    (hjacobi : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s,
      δ a (δ b c) + δ b (δ c a) + δ c (δ a b) = 0) :
    PoissonBracket R A where
  toDerivation := δ
  apply_self' := δ.apply_self_eq_zero_of_adjoin_eq_top hs hself hskew
  map_apply' := δ.map_apply_eq_lie_of_adjoin_eq_top hs hskew hjacobi

/-- The values of `ofAdjoinEqTop` are those of the biderivation. -/
@[simp]
theorem ofAdjoinEqTop_apply (hs : adjoin R s = ⊤) (hself : ∀ a ∈ s, δ a a = 0)
    (hskew : ∀ a ∈ s, ∀ b ∈ s, δ a b + δ b a = 0)
    (hjacobi : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s,
      δ a (δ b c) + δ b (δ c a) + δ c (δ a b) = 0) (a : A) :
    ofAdjoinEqTop δ hs hself hskew hjacobi a = δ a := (rfl)

end OfAdjoin

/-! ### Homomorphisms -/

/-- An algebra homomorphism `f : A → B` is a **Poisson homomorphism** from `π` to `ρ` when
`f {a, b} = {f a, f b}` for all `a` and `b`. -/
def IsPoissonHom (π : PoissonBracket R A) (ρ : PoissonBracket R B) (f : A →ₐ[R] B) : Prop :=
  ∀ a b, f (π a b) = ρ (f a) (f b)

section IsPoissonHom

variable {π : PoissonBracket R A} {ρ : PoissonBracket R B} {σ : PoissonBracket R C}

/-- The defining condition of a Poisson homomorphism. -/
theorem isPoissonHom_iff {f : A →ₐ[R] B} :
    IsPoissonHom π ρ f ↔ ∀ a b, f (π a b) = ρ (f a) (f b) := .rfl

/-- A Poisson homomorphism carries brackets to brackets. -/
theorem IsPoissonHom.map_apply {f : A →ₐ[R] B} (hf : IsPoissonHom π ρ f) (a b : A) :
    f (π a b) = ρ (f a) (f b) := hf a b

/-- The identity is a Poisson homomorphism. -/
theorem IsPoissonHom.id (π : PoissonBracket R A) : IsPoissonHom π π (.id R A) := fun _ _ ↦ rfl

/-- The composite of Poisson homomorphisms is a Poisson homomorphism. -/
theorem IsPoissonHom.comp {g : B →ₐ[R] C} {f : A →ₐ[R] B} (hg : IsPoissonHom ρ σ g)
    (hf : IsPoissonHom π ρ f) : IsPoissonHom π σ (g.comp f) := fun a b ↦ by
  simp [hf.map_apply, hg.map_apply]

/-- The inverse of an isomorphism that is a Poisson homomorphism is a Poisson homomorphism. -/
theorem IsPoissonHom.symm {e : A ≃ₐ[R] B} (he : IsPoissonHom π ρ e) :
    IsPoissonHom ρ π (e.symm : B →ₐ[R] A) := fun a b ↦ e.injective <| by
  simpa using (he.map_apply (e.symm a) (e.symm b)).symm

/-- The bracket on `B` transported along an isomorphism `A ≃ B`. -/
private def transport (e : A ≃ₐ[R] B) (π : PoissonBracket R A) : PoissonBracket R B :=
  ofBilinear
    (.mk₂ R (fun a b ↦ e (π (e.symm a) (e.symm b))) (by simp) (by simp) (by simp) (by simp))
    (fun a ↦ by simp) (fun a b c ↦ by simp) fun a b c ↦ by
      simpa using congrArg e (π.jacobi (e.symm a) (e.symm b) (e.symm c))

private theorem transport_apply (e : A ≃ₐ[R] B) (π : PoissonBracket R A) (a b : B) :
    transport e π a b = e (π (e.symm a) (e.symm b)) := (rfl)

/-- The transport of Poisson brackets along an isomorphism of algebras: the bracket on `B` for which
the isomorphism `A ≃ B` is a Poisson homomorphism. -/
def congr (e : A ≃ₐ[R] B) : PoissonBracket R A ≃ PoissonBracket R B where
  toFun := transport e
  invFun := transport e.symm
  left_inv π := by ext; simp [transport_apply]
  right_inv ρ := by ext; simp [transport_apply]

/-- The values of the transported bracket. -/
@[simp]
theorem congr_apply (e : A ≃ₐ[R] B) (π : PoissonBracket R A) (a b : B) :
    congr e π a b = e (π (e.symm a) (e.symm b)) := transport_apply e π a b

/-- The inverse of the transport along `e` is the transport along `e.symm`. -/
@[simp]
theorem congr_symm (e : A ≃ₐ[R] B) : (congr e).symm = congr e.symm := (rfl)

/-- Transport along the identity. -/
@[simp]
theorem congr_refl : congr (.refl : A ≃ₐ[R] A) = .refl (PoissonBracket R A) := by
  ext; simp

/-- Transport along a composite. -/
theorem congr_trans (e : A ≃ₐ[R] B) (e' : B ≃ₐ[R] C) :
    congr (e.trans e') = (congr e).trans (congr e') := by
  ext; simp

/-- An isomorphism is a Poisson homomorphism exactly when it transports one bracket to the other. -/
theorem isPoissonHom_iff_congr_eq {e : A ≃ₐ[R] B} : IsPoissonHom π ρ e ↔ congr e π = ρ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · ext a b
    simpa using h.map_apply (e.symm a) (e.symm b)
  · rintro rfl a b
    simp

/-- An isomorphism is a Poisson homomorphism to the transported bracket. -/
theorem isPoissonHom_congr (e : A ≃ₐ[R] B) (π : PoissonBracket R A) :
    IsPoissonHom π (congr e π) e :=
  isPoissonHom_iff_congr_eq.2 rfl

/-- If `f {a, b} = {f a, f b}` for a fixed `a` and all `b` in a set `s`, then this holds for all `b`
in the subalgebra generated by `s`. -/
theorem map_apply_eq_of_mem_adjoin {f : A →ₐ[R] B} {s : Set A} {a b : A}
    (h : ∀ b ∈ s, f (π a b) = ρ (f a) (f b)) (hb : b ∈ adjoin R s) :
    f (π a b) = ρ (f a) (f b) := by
  induction hb using adjoin_induction with
  | mem b hb => exact h b hb
  | algebraMap r => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]

/-- To be a Poisson homomorphism can be tested on algebra generators of the source. -/
theorem isPoissonHom_of_adjoin_eq_top {f : A →ₐ[R] B} {s : Set A} (hs : adjoin R s = ⊤)
    (h : ∀ a ∈ s, ∀ b ∈ s, f (π a b) = ρ (f a) (f b)) : IsPoissonHom π ρ f := by
  have hmem (a : A) : a ∈ adjoin R s := hs ▸ mem_top
  exact fun a b ↦ map_apply_eq_of_mem_adjoin (fun b hb ↦ by
    rw [← π.apply_skew, ← ρ.apply_skew, map_neg, map_apply_eq_of_mem_adjoin (h b hb) (hmem a)])
    (hmem b)

/-- Poisson brackets that agree on algebra generators are equal. -/
theorem ext_of_adjoin_eq_top {π ρ : PoissonBracket R A} {s : Set A} (hs : adjoin R s = ⊤)
    (h : ∀ a ∈ s, ∀ b ∈ s, π a b = ρ a b) : π = ρ :=
  ext fun a b ↦ by
    simpa using (isPoissonHom_of_adjoin_eq_top (f := .id R A) hs (by simpa using h)).map_apply a b

end IsPoissonHom

end PoissonBracket

end TauCeti
