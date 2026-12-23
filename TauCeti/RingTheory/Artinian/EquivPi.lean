/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.LinearAlgebra.Dimension.Pi
import TauCeti.RingTheory.NormTrace.Pi

/-!
# Components of elements of a reduced Artinian ring

A reduced Artinian ring `Q` is the finite product of its residue fields `Q ⧸ m` over its maximal
ideals `m` (`IsArtinianRing.equivPi`). This file describes the element
`(IsArtinianRing.equivPi Q).symm t` of `Q` with prescribed components `t m` in the residue fields:
its component in `Q ⧸ m` is `t m` (`IsArtinianRing.mk_equivPi_symm`), it is characterized by these
components (`IsArtinianRing.eq_equivPi_symm_iff`), it is a unit exactly when every component is
nonzero (`IsArtinianRing.isUnit_equivPi_symm_iff`), and it is `0` exactly when every component is
`0` (`IsArtinianRing.equivPi_symm_eq_zero_iff`). A product `x * y` is determined by its
components where `x` does not vanish, among products `x' * y'` whose factor `x'` vanishes
wherever `x` does (`IsArtinianRing.mul_eq_mul_of_forall_mk`). If the component of `x` in each
residue field is `±1` times that of `y`, then `x = ε * y` for an element `ε` of `Q` with `ε * ε = 1`
(`IsArtinianRing.exists_mul_self_eq_one_and_eq_mul`).

The **componentwise inverse** `x⁺` of `x` (`IsArtinianRing.componentwiseInv`) is the element whose
component in each residue field is the inverse of that of `x`, with `0⁻¹ = 0`
(`IsArtinianRing.mk_componentwiseInv`). It is a multiplicative involution of `Q` that inverts the
units, keeps the zero components and inverts the others; so, unlike `Ring.inverse`, it does not
send every non-unit to `0` (`IsArtinianRing.componentwiseInv_prodMk`). It is characterized
without reference to the residue fields as the unique `y` with `x * y * x = x` and
`y * x * y = y` (`IsArtinianRing.componentwiseInv_eq_iff`), and ring homomorphisms between reduced
Artinian rings commute with it (`IsArtinianRing.map_componentwiseInv`). Torsions of chain
complexes in a total ring of fractions with zero components transform by it under duality.

It also records that a ring homomorphism `g : Q →+* Q'` out of an Artinian ring induces, for each
maximal ideal `m'` of `Q'`, a homomorphism from a residue field of `Q` to `Q' ⧸ m'`
(`IsArtinianRing.exists_quotient_ringHom_mk_comp`), because every prime ideal of `Q` is maximal.

Conversely, a maximal ideal `p` of a ring `R` extends along `f : R →+* Q` to a maximal ideal of a
reduced Artinian ring `Q`, unless the extension is the unit ideal, provided distinct primes of `Q`
contract to distinct primes of `R` (`IsArtinianRing.isMaximal_map_of_injective_comap`). Then
`Q ⧸ p Q` is a single residue field of `Q`. The extension is never the unit ideal when `Q` is a
faithfully flat `R`-algebra, for instance free and nontrivial
(`IsArtinianRing.isMaximal_map_of_faithfullyFlat`): then the residue field `R ⧸ p` has exactly one
field component above it.

Over a field `k`, a finite reduced `k`-algebra `Q` has dimension the sum of the dimensions of its
residue fields (`IsArtinianRing.sum_finrank_quotient_maximalSpectrum`), and the norm of `x ∈ Q` is
the product of the norms of its components (`IsArtinianRing.norm_eq_prod_norm_quotient`).
In dimension two, a reduced commutative algebra over a field is a field or a product of
two copies of the base field.
-/

public section

namespace IsArtinianRing

attribute [local instance] Ideal.Quotient.field

variable {Q : Type*} [CommRing Q] [IsArtinianRing Q]

/-- For a ring homomorphism `g : Q →+* Q'` out of an Artinian ring and a maximal ideal `m'` of
`Q'`, the preimage of `m'` is a maximal ideal `p` of `Q`, and `g` induces a homomorphism of residue
fields `ψ : Q ⧸ p →+* Q' ⧸ m'`. -/
theorem exists_quotient_ringHom_mk_comp {Q' : Type*} [CommRing Q'] (g : Q →+* Q')
    (m' : MaximalSpectrum Q') :
    ∃ (p : MaximalSpectrum Q) (ψ : Q ⧸ p.asIdeal →+* Q' ⧸ m'.asIdeal),
      ∀ x, Ideal.Quotient.mk m'.asIdeal (g x) = ψ (Ideal.Quotient.mk p.asIdeal x) :=
  -- The preimage of `m'` is prime, hence maximal in the Artinian ring `Q`.
  ⟨⟨m'.asIdeal.comap g, isMaximal_of_isPrime _⟩, Ideal.quotientMap m'.asIdeal g le_rfl,
    fun _ ↦ Ideal.quotientMap_mk.symm⟩

variable [IsReduced Q]

/-- The component in `Q ⧸ m` of the element with components `t` is `t m`. -/
@[simp]
theorem mk_equivPi_symm (t : ∀ m : MaximalSpectrum Q, Q ⧸ m.asIdeal) (m : MaximalSpectrum Q) :
    Ideal.Quotient.mk m.asIdeal ((equivPi Q).symm t) = t m := by
  rw [← equivPi_apply, AlgEquiv.apply_symm_apply]

/-- An element of `Q` is the element with components `t` exactly when its component in each
residue field `Q ⧸ m` is `t m`. -/
theorem eq_equivPi_symm_iff {t : ∀ m : MaximalSpectrum Q, Q ⧸ m.asIdeal} {x : Q} :
    x = (equivPi Q).symm t ↔ ∀ m : MaximalSpectrum Q, Ideal.Quotient.mk m.asIdeal x = t m := by
  simp_rw [AlgEquiv.eq_symm_apply, funext_iff, equivPi_apply]

/-- The element with components `t` is a unit exactly when every component is nonzero. -/
theorem isUnit_equivPi_symm_iff {t : ∀ m : MaximalSpectrum Q, Q ⧸ m.asIdeal} :
    IsUnit ((equivPi Q).symm t) ↔ ∀ m, t m ≠ 0 := by
  simp_rw [isUnit_map_iff, Pi.isUnit_iff, isUnit_iff_ne_zero]

/-- The element with components `t` is `0` exactly when every component is `0`. -/
theorem equivPi_symm_eq_zero_iff {t : ∀ m : MaximalSpectrum Q, Q ⧸ m.asIdeal} :
    (equivPi Q).symm t = 0 ↔ ∀ m, t m = 0 := by
  rw [map_eq_zero_iff _ (equivPi Q).symm.injective, funext_iff]
  simp_rw [Pi.zero_apply]

/-- **Products are determined by the components where a factor does not vanish.** If `x'`
vanishes in every residue field `Q ⧸ m` in which `x` does, and `x * y` and `x' * y'` agree in every
residue field in which `x` does not vanish, then `x * y = x' * y'`: in the other residue fields
both products vanish. -/
theorem mul_eq_mul_of_forall_mk {x x' y y' : Q}
    (h₀ : ∀ m : MaximalSpectrum Q,
      Ideal.Quotient.mk m.asIdeal x = 0 → Ideal.Quotient.mk m.asIdeal x' = 0)
    (h : ∀ m : MaximalSpectrum Q, Ideal.Quotient.mk m.asIdeal x ≠ 0 →
      Ideal.Quotient.mk m.asIdeal (x * y) = Ideal.Quotient.mk m.asIdeal (x' * y')) :
    x * y = x' * y' := by
  refine (equivPi Q).injective (funext fun m ↦ ?_)
  simp only [equivPi_apply]
  by_cases hx : Ideal.Quotient.mk m.asIdeal x = 0
  · rw [map_mul, map_mul, hx, h₀ m hx, zero_mul, zero_mul]
  · exact h m hx

/-- If in each residue field `Q ⧸ m` the component of `x` is `(-1) ^ k m` times that of `y`, then
`x = ε * y` for some `ε : Q` with `ε * ε = 1`, namely the element with components `(-1) ^ k m`. -/
theorem exists_mul_self_eq_one_and_eq_mul {x y : Q} (k : MaximalSpectrum Q → ℕ)
    (h : ∀ m : MaximalSpectrum Q,
      Ideal.Quotient.mk m.asIdeal x = (-1) ^ k m * Ideal.Quotient.mk m.asIdeal y) :
    ∃ ε : Q, ε * ε = 1 ∧ x = ε * y :=
  ⟨(equivPi Q).symm fun m ↦ (-1) ^ k m,
    (equivPi Q).injective (funext fun m ↦ by simp [← mul_pow]),
    (equivPi Q).injective (funext fun m ↦ by simp [h])⟩

/-! ### The componentwise inverse -/

/-- **The componentwise inverse** in a reduced Artinian ring `Q`: the element whose component in
each residue field `Q ⧸ m` is the inverse of the component of `x`, with the convention `0⁻¹ = 0`
in each field (`IsArtinianRing.mk_componentwiseInv`). It is multiplicative, and it inverts the
units of `Q` (`IsArtinianRing.componentwiseInv_unit`), but unlike `Ring.inverse` it does not send
every non-unit to `0`: a component on which `x` vanishes stays `0`, and every other component is
inverted. It is the unique `y` with `x * y * x = x` and `y * x * y = y`
(`IsArtinianRing.componentwiseInv_eq_iff`). -/
noncomputable def componentwiseInv : Q →*₀ Q where
  toFun x := (equivPi Q).symm fun m ↦ (Ideal.Quotient.mk m.asIdeal x)⁻¹
  map_zero' := (equivPi Q).symm_apply_eq.2 <| funext fun _ ↦ by simp
  map_one' := (equivPi Q).symm_apply_eq.2 <| funext fun _ ↦ by simp
  map_mul' x y := (equivPi Q).symm_apply_eq.2 <| funext fun _ ↦ by simp [mul_comm]

/-- The component of the componentwise inverse of `x` in the residue field `Q ⧸ m` is the inverse
of the component of `x`. -/
@[simp]
theorem mk_componentwiseInv (x : Q) (m : MaximalSpectrum Q) :
    Ideal.Quotient.mk m.asIdeal (componentwiseInv x) = (Ideal.Quotient.mk m.asIdeal x)⁻¹ :=
  mk_equivPi_symm _ m

/-- An element of `Q` is the componentwise inverse of `x` exactly when its component in each
residue field `Q ⧸ m` is the inverse of the component of `x`. -/
theorem eq_componentwiseInv_iff {x y : Q} :
    y = componentwiseInv x ↔
      ∀ m : MaximalSpectrum Q, Ideal.Quotient.mk m.asIdeal y = (Ideal.Quotient.mk m.asIdeal x)⁻¹ :=
  eq_equivPi_symm_iff

/-- The componentwise inverse is an involution. -/
@[simp]
theorem componentwiseInv_componentwiseInv (x : Q) : componentwiseInv (componentwiseInv x) = x :=
  (eq_componentwiseInv_iff.2 fun m ↦ by rw [mk_componentwiseInv, inv_inv]).symm

/-- The componentwise inverse is an involution, as a function. -/
theorem componentwiseInv_involutive : Function.Involutive (componentwiseInv (Q := Q)) :=
  componentwiseInv_componentwiseInv

/-- **The componentwise inverse is a weak inverse**: `x * x⁺ * x = x` for the componentwise inverse
`x⁺` of `x`. -/
@[simp]
theorem mul_componentwiseInv_mul_cancel (x : Q) : x * componentwiseInv x * x = x :=
  (equivPi Q).injective <| funext fun m ↦ by
    simp only [map_mul, equivPi_apply, mk_componentwiseInv, mul_inv_mul_cancel]

/-- The componentwise inverse `x⁺` of `x` satisfies `x⁺ * x * x⁺ = x⁺`. -/
@[simp]
theorem componentwiseInv_mul_self_mul_componentwiseInv (x : Q) :
    componentwiseInv x * x * componentwiseInv x = componentwiseInv x := by
  simpa using mul_componentwiseInv_mul_cancel (componentwiseInv x)

/-- **Uniqueness of the weak inverse**: `y` is the componentwise inverse of `x` exactly when
`x * y * x = x` and `y * x * y = y`. In particular the componentwise inverse does not depend on the
decomposition of `Q` into fields. -/
theorem componentwiseInv_eq_iff {x y : Q} :
    componentwiseInv x = y ↔ x * y * x = x ∧ y * x * y = y := by
  refine ⟨fun h ↦ h ▸ ⟨mul_componentwiseInv_mul_cancel x,
    componentwiseInv_mul_self_mul_componentwiseInv x⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  refine (eq_componentwiseInv_iff.2 fun m ↦ ?_).symm
  have h₁ := congrArg (Ideal.Quotient.mk m.asIdeal) h₁
  have h₂ := congrArg (Ideal.Quotient.mk m.asIdeal) h₂
  simp only [map_mul] at h₁ h₂
  -- In the field `Q ⧸ m`, `a * b * a = a` and `b * a * b = b` force `b = a⁻¹`.
  by_cases ha : Ideal.Quotient.mk m.asIdeal x = 0
  · rw [ha, mul_zero, zero_mul] at h₂
    rw [ha, inv_zero, ← h₂]
  · refine eq_inv_of_mul_eq_one_right (mul_right_cancel₀ ha ?_)
    rw [one_mul, h₁]

/-- The componentwise inverse of `x` vanishes exactly when `x` does. -/
@[simp]
theorem componentwiseInv_eq_zero_iff {x : Q} : componentwiseInv x = 0 ↔ x = 0 := by
  rw [componentwiseInv_eq_iff]
  simp only [mul_zero, zero_mul, and_true]
  exact ⟨fun h ↦ h.symm, fun h ↦ h ▸ rfl⟩

/-- The componentwise inverse of `x` is a unit exactly when `x` is. -/
@[simp]
theorem isUnit_componentwiseInv_iff {x : Q} : IsUnit (componentwiseInv x) ↔ IsUnit x := by
  refine ⟨fun h ↦ ?_, IsUnit.map componentwiseInv⟩
  simpa using h.map componentwiseInv

/-- On a unit, the componentwise inverse is the inverse. -/
@[simp]
theorem componentwiseInv_unit (u : Qˣ) : componentwiseInv (u : Q) = ↑u⁻¹ :=
  componentwiseInv_eq_iff.2 ⟨by simp, by simp⟩

/-- The componentwise inverse commutes with negation. -/
@[simp]
theorem componentwiseInv_neg (x : Q) : componentwiseInv (-x) = -componentwiseInv x :=
  componentwiseInv_eq_iff.2 ⟨by simp, by simp⟩

/-- In a field the componentwise inverse is the inverse, with `0⁻¹ = 0`. -/
@[simp]
theorem componentwiseInv_eq_inv {K : Type*} [Field K] (x : K) : componentwiseInv x = x⁻¹ :=
  componentwiseInv_eq_iff.2 ⟨mul_inv_mul_cancel x, by
    simpa only [inv_inv] using mul_inv_mul_cancel x⁻¹⟩

/-- **Naturality of the componentwise inverse**: a ring homomorphism `g : Q →+* Q'` between
reduced Artinian rings commutes with the componentwise inverses. -/
theorem map_componentwiseInv {Q' : Type*} [CommRing Q'] [IsArtinianRing Q'] [IsReduced Q']
    (g : Q →+* Q') (x : Q) : g (componentwiseInv x) = componentwiseInv (g x) := by
  refine (componentwiseInv_eq_iff.2 ⟨?_, ?_⟩).symm <;>
    rw [← map_mul, ← map_mul] <;> simp

/-- The componentwise inverse of a product of two reduced Artinian rings is computed factorwise. In
particular, for fields `K` and `L` and `a ≠ 0`, the componentwise inverse of `(a, 0)` in `K × L` is
`(a⁻¹, 0)`, while `Ring.inverse` sends this non-unit to `0`. -/
@[simp]
theorem componentwiseInv_prodMk {Q' : Type*} [CommRing Q'] [IsArtinianRing Q'] [IsReduced Q']
    (x : Q) (y : Q') : componentwiseInv (x, y) = (componentwiseInv x, componentwiseInv y) :=
  componentwiseInv_eq_iff.2 ⟨by simp, by simp⟩

/-- **Extensions of maximal ideals to a reduced Artinian ring.** Let `f : R →+* Q` be a ring
homomorphism into a reduced Artinian ring such that distinct primes of `Q` contract to distinct
primes of `R`. Then the extension `p Q` of a maximal ideal `p` of `R` is a maximal ideal of `Q`,
unless it is the unit ideal. -/
theorem isMaximal_map_of_injective_comap {R : Type*} [CommRing R] (f : R →+* Q)
    (hf : Function.Injective (PrimeSpectrum.comap f)) {p : Ideal R} [hp : p.IsMaximal]
    (hpQ : p.map f ≠ ⊤) : (p.map f).IsMaximal := by
  obtain ⟨q, hq, hpq⟩ := Ideal.exists_le_maximal _ hpQ
  -- Every prime of `Q` containing `p Q` contracts to `p`, hence is `q`.
  have hcomap {P : Ideal Q} (hP : P.IsPrime) (hle : p.map f ≤ P) : P.comap f = p :=
    (hp.eq_of_le (hP.comap f).ne_top (Ideal.map_le_iff_le_comap.1 hle)).symm
  have hunique {P : Ideal Q} (hP : P.IsPrime) (hle : p.map f ≤ P) : P = q :=
    congrArg PrimeSpectrum.asIdeal <| hf (a₁ := ⟨P, hP⟩) (a₂ := ⟨q, hq.isPrime⟩) <|
      PrimeSpectrum.ext <| (hcomap hP hle).trans (hcomap hq.isPrime hpq).symm
  -- `Q` is semisimple, so its quotient by `p Q` is reduced and `p Q` is radical.
  have := isSemisimpleRing_of_isReduced Q
  have := (Ideal.Quotient.mk (p.map f)).isSemisimpleRing_of_surjective Ideal.Quotient.mk_surjective
  have hrad : (p.map f).IsRadical := (Ideal.isRadical_iff_quotient_reduced _).2 inferInstance
  have hq' : p.map f = q := hpq.antisymm <| by
    rw [← hrad.radical, Ideal.radical_eq_sInf]
    exact le_sInf fun P ⟨hle, hP⟩ ↦ (hunique hP hle).ge
  exact hq' ▸ hq

/-- **Extensions of maximal ideals to a faithfully flat reduced Artinian algebra.** Let `Q` be a
reduced Artinian `R`-algebra that is faithfully flat over `R`, for instance free and nontrivial,
such that distinct primes of `Q` contract to distinct primes of `R`. Then the extension `p Q` of a
maximal ideal `p` of `R` is a maximal ideal of `Q`, the unique prime of `Q` over `p`. -/
theorem isMaximal_map_of_faithfullyFlat {R : Type*} [CommRing R] [Algebra R Q]
    [Module.FaithfullyFlat R Q] (hf : Function.Injective (PrimeSpectrum.comap (algebraMap R Q)))
    (p : Ideal R) [hp : p.IsMaximal] : (p.map (algebraMap R Q)).IsMaximal :=
  isMaximal_map_of_injective_comap _ hf fun h ↦ hp.ne_top <| by
    rw [← p.comap_map_eq_self_of_faithfullyFlat (B := Q), h, Ideal.comap_top]

section Field

variable (k : Type*) [Field k] [Algebra k Q] [Module.Finite k Q] [Fintype (MaximalSpectrum Q)]

omit [IsArtinianRing Q] in
/-- The dimension of a finite reduced algebra `Q` over a field `k` is the sum of the dimensions of
its residue fields `Q ⧸ m`. -/
theorem sum_finrank_quotient_maximalSpectrum :
    ∑ m : MaximalSpectrum Q, Module.finrank k (Q ⧸ m.asIdeal) = Module.finrank k Q := by
  have : IsArtinianRing Q := .of_finite k Q
  rw [← Module.finrank_pi_fintype, ((equivPi Q).restrictScalars k).toLinearEquiv.finrank_eq]

omit [IsArtinianRing Q] in
/-- The norm of an element `x` of a finite reduced algebra `Q` over a field `k` is the product of
the norms of its components `x mod m` in the residue fields `Q ⧸ m`. -/
theorem norm_eq_prod_norm_quotient (x : Q) :
    Algebra.norm k x = ∏ m : MaximalSpectrum Q, Algebra.norm k (Ideal.Quotient.mk m.asIdeal x) := by
  have : IsArtinianRing Q := .of_finite k Q
  rw [← Algebra.norm_eq_of_algEquiv ((equivPi Q).restrictScalars k), TauCeti.Algebra.norm_pi]
  simp only [AlgEquiv.coe_restrictScalars, equivPi_apply]

end Field

end IsArtinianRing

open Module in
/-- A reduced quadratic algebra over a field is a field or the split algebra. -/
theorem Algebra.isField_or_nonempty_algEquiv_prod_of_isReduced_of_finrank_eq_two
    (K A : Type*) [Field K] [CommRing A] [Algebra K A]
    [IsReduced A] (h : finrank K A = 2) : IsField A ∨ Nonempty (A ≃ₐ[K] K × K) := by
  have := finite_of_finrank_eq_succ h
  have := nontrivial_of_finrank_eq_succ h
  have : IsArtinianRing A := isArtinian_of_tower K inferInstance
  rcases subsingleton_or_nontrivial (MaximalSpectrum A) with hs | hn
  · have : IsLocalRing A := IsLocalRing.of_singleton_maximalSpectrum
    exact Or.inl (IsArtinianRing.isField_of_isReduced_of_isLocalRing A)
  let e := (IsArtinianRing.equivPi A).restrictScalars K
  exact Or.inr (e.nonempty_algEquiv_prod_of_pi_of_finrank_eq_two h)
