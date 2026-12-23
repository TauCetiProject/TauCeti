/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Lie
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Poisson brackets on commutative algebras

A Poisson bracket on a commutative `R`-algebra `A` is an `R`-bilinear alternating map
`{·, ·} : A × A → A` which is a derivation in each argument and satisfies the Jacobi identity.
We bundle it as `TauCeti.PoissonBracket R A`, a derivation of `A` with values in the `A`-module
`Derivation R A A`. For `π : PoissonBracket R A` the derivation `π a` is `{a, ·}`, the Hamiltonian
derivation of `a`, and `π a b` is `{a, b}`.

The bracket is a term and not a class on `A`, since one algebra can carry several Poisson brackets,
for example the multiples of a given one.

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
theorem neg_swap (a b : A) : -π b a = π a b := by
  have h := π.apply_self (a + b)
  simp only [map_add, add_apply, apply_self, zero_add, add_zero] at h
  exact (eq_neg_of_add_eq_zero_right h).symm

/-- The Hamiltonian derivation of `{a, b}` is the commutator of the Hamiltonian derivations of `a`
and `b`. -/
theorem map_apply (a b : A) : π (π a b) = ⁅π a, π b⁆ := π.map_apply' a b

/-- The **Jacobi identity** in cyclic form. -/
theorem jacobi (a b c : A) : π a (π b c) + π b (π c a) + π c (π a b) = 0 := by
  rw [← π.neg_swap c (π a b), π.map_apply, Derivation.commutator_apply, ← π.neg_swap c a, map_neg]
  abel

/-- The Leibniz rule for the Hamiltonian derivation of a product. -/
theorem leibniz (a b : A) : π (a * b) = a • π b + b • π a := π.toDerivation.leibniz a b

/-- The Leibniz rule in the first argument. In the second argument it is `Derivation.leibniz`. -/
theorem mul_apply (a b c : A) : π (a * b) c = a * π b c + b * π a c := by
  simp [π.leibniz]

/-- Constants are Casimir elements: they have zero Hamiltonian derivation. -/
@[simp]
theorem map_algebraMap (r : R) : π (algebraMap R A r) = 0 := π.toDerivation.map_algebraMap r

end Identities

/-- The zero Poisson bracket. -/
instance : Zero (PoissonBracket R A) where
  zero := { toDerivation := 0, apply_self' := by simp, map_apply' := by simp }

instance : Inhabited (PoissonBracket R A) := ⟨0⟩

/-- All values of the zero Poisson bracket vanish. -/
@[simp]
theorem zero_apply (a : A) : (0 : PoissonBracket R A) a = 0 := (rfl)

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

private theorem add_swap_eq_zero (hs : adjoin R s = ⊤)
    (hskew : ∀ a ∈ s, ∀ b ∈ s, δ a b + δ b a = 0) (a b : A) : δ a b + δ b a = 0 := by
  have step (c : A) (hc : ∀ b ∈ s, δ c b + δ b c = 0) (b : A) : δ c b + δ b c = 0 := by
    induction (hs ▸ mem_top : b ∈ adjoin R s) using adjoin_induction with
    | mem b hb => exact hc b hb
    | algebraMap r => simp
    | add x y _ _ hx hy => simp only [map_add, add_apply]; linear_combination hx + hy
    | mul x y _ _ hx hy =>
      simp only [Derivation.leibniz, add_apply, smul_apply, smul_eq_mul]
      linear_combination x * hy + y * hx
  exact step a (fun c hc ↦ (add_comm _ _).trans (step c (hskew c hc) a)) b

private theorem self_eq_zero (hs : adjoin R s = ⊤) (hself : ∀ a ∈ s, δ a a = 0)
    (hskew : ∀ a ∈ s, ∀ b ∈ s, δ a b + δ b a = 0) (a : A) : δ a a = 0 := by
  have h := add_swap_eq_zero δ hs hskew
  induction (hs ▸ mem_top : a ∈ adjoin R s) using adjoin_induction with
  | mem a ha => exact hself a ha
  | algebraMap r => simp
  | add x y _ _ hx hy => simp only [map_add, add_apply]; linear_combination hx + hy + h x y
  | mul x y _ _ hx hy =>
    simp only [Derivation.leibniz, add_apply, smul_apply, smul_eq_mul]
    linear_combination x ^ 2 * hy + y ^ 2 * hx + x * y * h x y

private theorem map_apply_of_adjoin (hs : adjoin R s = ⊤) (hskew : ∀ a b, δ a b + δ b a = 0)
    (hjacobi : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s,
      δ a (δ b c) + δ b (δ c a) + δ c (δ a b) = 0) (a b : A) :
    δ (δ a b) = ⁅δ a, δ b⁆ := by
  have hneg (x y : A) : δ x y = -δ y x := eq_neg_of_add_eq_zero_left (hskew x y)
  -- The identity is a derivation in its last argument, so it is enough to test it on `s` there.
  have hext {a b : A} (h : ∀ c ∈ s, δ (δ a b) c = ⁅δ a, δ b⁆ c) : δ (δ a b) = ⁅δ a, δ b⁆ :=
    Derivation.ext_of_adjoin_eq_top s hs h
  -- It is invariant under rotation, so each argument can be moved to the last place in turn.
  have hrot {a b c : A} (h : δ (δ a b) = ⁅δ a, δ b⁆) : δ (δ b c) a = ⁅δ b, δ c⁆ a := by
    have h := congr($h c)
    simp only [Derivation.commutator_apply] at h ⊢
    rw [hneg (δ b c) a, hneg c a, hneg b a, map_neg, map_neg, hneg c (δ a b), h]
    ring
  have h₁ (a : A) (ha : a ∈ s) (b : A) (hb : b ∈ s) : δ (δ a b) = ⁅δ a, δ b⁆ :=
    hext fun c hc ↦ by
      have h := hjacobi a ha b hb c hc
      rw [hneg c a, map_neg] at h
      rw [hneg, Derivation.commutator_apply]
      linear_combination -h
  have h₂ (a : A) (ha : a ∈ s) (b : A) : δ (δ a b) = ⁅δ a, δ b⁆ :=
    hext fun c hc ↦ hrot (h₁ c hc a ha)
  exact hext fun c hc ↦ hrot (h₂ c hc a)

/-- A Poisson bracket from a derivation `δ : A → Derivation R A A`, that is, a biderivation
`(a, b) ↦ δ a b`, which on a set of `R`-algebra generators of `A` is alternating and satisfies the
Jacobi identity in cyclic form. -/
def ofAdjoinEqTop (hs : adjoin R s = ⊤) (hself : ∀ a ∈ s, δ a a = 0)
    (hskew : ∀ a ∈ s, ∀ b ∈ s, δ a b + δ b a = 0)
    (hjacobi : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s,
      δ a (δ b c) + δ b (δ c a) + δ c (δ a b) = 0) :
    PoissonBracket R A where
  toDerivation := δ
  apply_self' := self_eq_zero δ hs hself hskew
  map_apply' := map_apply_of_adjoin δ hs (add_swap_eq_zero δ hs hskew) hjacobi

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

/-- To be a Poisson homomorphism can be tested on algebra generators of the source. -/
theorem isPoissonHom_of_adjoin_eq_top {f : A →ₐ[R] B} {s : Set A} (hs : adjoin R s = ⊤)
    (h : ∀ a ∈ s, ∀ b ∈ s, f (π a b) = ρ (f a) (f b)) : IsPoissonHom π ρ f := by
  have step (a : A) (ha : ∀ b ∈ s, f (π a b) = ρ (f a) (f b)) (b : A) :
      f (π a b) = ρ (f a) (f b) := by
    induction (hs ▸ mem_top : b ∈ adjoin R s) using adjoin_induction with
    | mem b hb => exact ha b hb
    | algebraMap r => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | mul x y _ _ hx hy => simp [hx, hy]
  exact fun a ↦ step a fun b hb ↦ by
    rw [← π.neg_swap, ← ρ.neg_swap, map_neg, step b (h b hb) a]

/-- Poisson brackets that agree on algebra generators are equal. -/
theorem ext_of_adjoin_eq_top {π ρ : PoissonBracket R A} {s : Set A} (hs : adjoin R s = ⊤)
    (h : ∀ a ∈ s, ∀ b ∈ s, π a b = ρ a b) : π = ρ :=
  ext (isPoissonHom_of_adjoin_eq_top (f := .id R A) hs h)

end IsPoissonHom

end PoissonBracket

end TauCeti
