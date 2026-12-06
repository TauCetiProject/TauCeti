/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.IntegralOrder.Maximal
import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Maximality of an order at a prime

Let `D` be a commutative ring, `π ∈ D` and `O` a `D`-algebra. We say that `O` is *maximal at `π`*
if every subring of `O[1/π]` that contains the image of `O` and is finitely generated as a
`D`-module is that image. For `D = ℤ` and `π = p` a prime this is the local maximality of a ring
free of finite rank over `ℤ` used by Davenport–Heilbronn and Bhargava–Shankar–Tsimerman: an
overring of `O` inside `O[1/p]` has index a power of `p`, so maximality at `p` says that `O` has
no proper finite overring of `p`-power index. For a discrete valuation ring `D` with uniformizer
`π` it is maximality of a finite `D`-algebra at `π`.

When `O` is finite over `D`, maximality at `π` says exactly that `O` is integrally closed in
`O[1/π]`: a `D`-finite overring consists of integral elements, and an integral element `x`
generates the `D`-finite overring `O[x]`. Consequently an integrally closed domain is maximal at
every `π` with nonzero image, and the ring of integers of a number field is maximal at every prime.

Over `ℤ` maximality at every prime is the same as global maximality. If `Λ` is a `ℤ`-order in a
commutative `ℚ`-algebra `E`, then `Λ` is maximal at `p` exactly when every element `x ∈ E` integral
over `ℤ` with `pᵏ x ∈ Λ` for some `k` already lies in `Λ`. A maximal order contains every integral
element of `E`, so it is maximal at every prime. Conversely, if `Λ ⊆ Γ` are orders then for
`x ∈ Γ` some `n ≠ 0` has `n x ∈ Λ`, and removing the prime factors of `n` one at a time shows
`x ∈ Λ` when `Λ` is maximal at every prime.

## Main definitions

* `TauCeti.IntegralOrder.IsMaximalAt π O`: every `D`-finite subalgebra of `O[1/π]` over `O` is `⊥`.

## Main results

* `TauCeti.IntegralOrder.isMaximalAt_of_integralClosure_eq_bot` and
  `TauCeti.IntegralOrder.isMaximalAt_iff_integralClosure_eq_bot`: `O` is maximal at `π` if its
  integral closure in `O[1/π]` is `⊥`, and conversely when `O` is finite over `D`.
* `TauCeti.IntegralOrder.isMaximalAt_of_isIntegrallyClosed`: an integrally closed ring is
  maximal at every `π` whose image is a nonzerodivisor.
* `TauCeti.IntegralOrder.isMaximalAt_ringOfIntegers`: the ring of integers of a number field is
  maximal at every nonzero integer.
* `TauCeti.IntegralOrder.isMaximalAt_iff_forall_isIntegral`: for a finitely generated subring `Λ`
  of a commutative `ℚ`-algebra `E` and `p ≠ 0`, maximality of `Λ` at `p` in terms of elements of
  `E`.
* `TauCeti.IntegralOrder.IsMaximalOrder.mem_of_isIntegral`: a maximal order in a commutative
  algebra contains every integral element.
* `TauCeti.IntegralOrder.isMaximalOrder_iff_forall_isMaximalAt`: a `ℤ`-order in a commutative
  `ℚ`-algebra is a maximal order iff it is maximal at every prime.

## References

* H. Davenport and H. Heilbronn, *On the density of discriminants of cubic fields. II*, Proc. Roy.
  Soc. London Ser. A **322** (1971), 405–420.
* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second order
  terms*, Invent. Math. **193** (2013), 439–499, §§2–3 and the proof of Lemma 13.
-/

public section

namespace TauCeti.IntegralOrder

section Definition

variable {D : Type*} [CommRing D]

/-- A `D`-algebra `O` is *maximal at `π ∈ D`* if every subalgebra of `O[1/π]` over `O` (that is,
every subring containing the image of `O`) which is finitely generated as a `D`-module is the image
of `O`. -/
def IsMaximalAt (π : D) (O : Type*) [CommRing O] [Algebra D O] : Prop :=
  ∀ B : Subalgebra O (Localization.Away (algebraMap D O π)), Module.Finite D B → B = ⊥

variable {π : D} {O : Type*} [CommRing O] [Algebra D O]

/-- Unfolding `IsMaximalAt`: every `D`-finite subalgebra of `O[1/π]` over `O` is `⊥`. -/
theorem isMaximalAt_iff : IsMaximalAt π O ↔
    ∀ B : Subalgebra O (Localization.Away (algebraMap D O π)), Module.Finite D B → B = ⊥ :=
  Iff.rfl

/-- If the integral closure of `O` in `O[1/π]` is `⊥`, then `O` is maximal at `π`. -/
theorem isMaximalAt_of_integralClosure_eq_bot
    (h : integralClosure O (Localization.Away (algebraMap D O π)) = ⊥) : IsMaximalAt π O := by
  intro B hB
  have : Module.Finite O B := .of_restrictScalars_finite D O B
  rw [eq_bot_iff, ← h]
  exact fun x hx ↦ IsIntegral.of_mem_of_fg B (Module.Finite.iff_fg.1 inferInstance) x hx

/-- **Maximality is integral closedness in the localization.** For `O` finite over `D`, the ring
`O` is maximal at `π` exactly when every element of `O[1/π]` integral over `O` comes from `O`. -/
theorem isMaximalAt_iff_integralClosure_eq_bot [Module.Finite D O] :
    IsMaximalAt π O ↔ integralClosure O (Localization.Away (algebraMap D O π)) = ⊥ := by
  refine ⟨fun h ↦ eq_bot_iff.2 fun x hx ↦ ?_, isMaximalAt_of_integralClosure_eq_bot⟩
  have : Module.Finite O (Algebra.adjoin O {x}) := .of_fg hx.fg_adjoin_singleton
  have : Module.Finite D (Algebra.adjoin O {x}) := .trans O _
  rw [← h _ this]
  exact Algebra.self_mem_adjoin_singleton O x

/-- **Integrally closed rings are maximal.** An integrally closed ring `O` is maximal at every
`π ∈ D` whose image in `O` is a nonzerodivisor, for instance a nonzero image in a domain. -/
theorem isMaximalAt_of_isIntegrallyClosed [IsIntegrallyClosed O]
    (hπ : algebraMap D O π ∈ nonZeroDivisors O) : IsMaximalAt π O := by
  have hM : Submonoid.powers (algebraMap D O π) ≤ nonZeroDivisors O := Submonoid.powers_le.2 hπ
  have := IsIntegrallyClosedIn.of_isLocalization_of_le_nonZeroDivisors
    (A := Localization.Away (algebraMap D O π)) hM
  exact isMaximalAt_of_integralClosure_eq_bot
    ((IsIntegrallyClosedIn.integralClosure_eq_bot_iff _ (IsLocalization.injective _ hM)).2 this)

/-- **Rings of integers are maximal.** The ring of integers of a number field is maximal at every
nonzero integer, in particular at every prime. -/
theorem isMaximalAt_ringOfIntegers (K : Type*) [Field K] [NumberField K] {p : ℤ} (hp : p ≠ 0) :
    IsMaximalAt p (NumberField.RingOfIntegers K) :=
  isMaximalAt_of_isIntegrallyClosed (mem_nonZeroDivisors_of_ne_zero (by simpa using hp))

end Definition

section Rational

variable {E : Type*} [CommRing E] [Algebra ℚ E] {Λ : Subalgebra ℤ E}

/-- The natural number `p ≠ 0` is a unit in a `ℚ`-algebra. -/
private theorem isUnit_natCast {p : ℕ} (hp : p ≠ 0) : IsUnit (p : E) := by
  simpa using (IsUnit.mk0 (p : ℚ) (by exact_mod_cast hp)).map (algebraMap ℚ E)

/-- Over a `ℚ`-algebra `E`, the localization of a subring `Λ` away from `p ≠ 0`, as a ring
homomorphism to `E`. -/
private noncomputable def awayLift {p : ℕ} (hp : p ≠ 0) :
    Localization.Away (algebraMap ℤ Λ p) →+* E :=
  IsLocalization.Away.lift (algebraMap ℤ Λ p) (g := Λ.val.toRingHom)
    (by simpa using isUnit_natCast (E := E) hp)

private theorem awayLift_algebraMap {p : ℕ} (hp : p ≠ 0) (a : Λ) :
    awayLift hp (algebraMap Λ (Localization.Away (algebraMap ℤ Λ p)) a) = a :=
  IsLocalization.lift_eq _ a

private theorem powers_le_nonZeroDivisors {p : ℕ} (hp : p ≠ 0) :
    Submonoid.powers (algebraMap ℤ Λ p) ≤ nonZeroDivisors Λ := by
  refine Submonoid.powers_le.2 (mem_nonZeroDivisors_iff_right.2 fun x hx ↦ ?_)
  have hx' := congrArg Subtype.val hx
  simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, ZeroMemClass.coe_zero] at hx'
  exact Subtype.ext ((isUnit_natCast (E := E) hp).mul_left_eq_zero.1 (by simpa using hx'))

private theorem awayLift_injective {p : ℕ} (hp : p ≠ 0) :
    Function.Injective (awayLift (Λ := Λ) hp) :=
  IsLocalization.lift_injective_iff _ |>.2 fun _ _ ↦
    (IsLocalization.injective _ (powers_le_nonZeroDivisors hp)).eq_iff.trans
      Subtype.val_injective.eq_iff.symm

/-- `awayLift` as a homomorphism of `Λ`-algebras. -/
private noncomputable def awayLiftAlgHom {p : ℕ} (hp : p ≠ 0) :
    Localization.Away (algebraMap ℤ Λ p) →ₐ[Λ] E :=
  { awayLift hp with commutes' := awayLift_algebraMap hp }

private theorem awayLiftAlgHom_apply {p : ℕ} (hp : p ≠ 0)
    (z : Localization.Away (algebraMap ℤ Λ p)) : awayLiftAlgHom (Λ := Λ) hp z = awayLift hp z :=
  rfl

/-- An element `x` of `E` with `pᵏ x ∈ Λ` comes from `Λ[1/p]`. -/
private theorem exists_awayLift_eq {p : ℕ} (hp : p ≠ 0) {x : E} {k : ℕ}
    (hx : (p ^ k : ℤ) • x ∈ Λ) : ∃ z, awayLift (Λ := Λ) hp z = x := by
  refine ⟨IsLocalization.mk' _ (⟨_, hx⟩ : Λ)
    (⟨algebraMap ℤ Λ p ^ k, k, rfl⟩ : Submonoid.powers (algebraMap ℤ Λ p)), ?_⟩
  refine (IsLocalization.lift_mk'_spec _ _ _ _).2 ?_
  simp [zsmul_eq_mul]

/-- Every element of `Λ[1/p]` is sent into `Λ` after multiplication by a power of `p`. -/
private theorem exists_pow_smul_awayLift_mem {p : ℕ} (hp : p ≠ 0)
    (z : Localization.Away (algebraMap ℤ Λ p)) : ∃ k : ℕ, (p ^ k : ℤ) • awayLift hp z ∈ Λ := by
  obtain ⟨k, a, hz⟩ := IsLocalization.Away.surj (algebraMap ℤ Λ p) z
  refine ⟨k, ?_⟩
  have := congrArg (awayLift hp) hz
  rw [map_mul, map_pow, awayLift_algebraMap, awayLift_algebraMap] at this
  convert a.property using 1
  rw [← this, zsmul_eq_mul, mul_comm]
  simp

/-- **Maximality at `p` inside a `ℚ`-algebra.** Let `Λ` be a subring of a commutative `ℚ`-algebra
`E`, finitely generated as an abelian group, and `p ≠ 0`. Then `Λ` is maximal at `p` exactly when
every element `x ∈ E` integral over `ℤ` with `pᵏ x ∈ Λ` for some `k` lies in `Λ`. -/
theorem isMaximalAt_iff_forall_isIntegral [Module.Finite ℤ Λ] {p : ℕ} (hp : p ≠ 0) :
    IsMaximalAt (p : ℤ) Λ ↔
      ∀ x : E, IsIntegral ℤ x → ∀ k : ℕ, (p ^ k : ℤ) • x ∈ Λ → x ∈ Λ := by
  rw [isMaximalAt_iff_integralClosure_eq_bot]
  constructor
  · intro h x hx k hk
    obtain ⟨z, rfl⟩ := exists_awayLift_eq hp hk
    have hz' : z ∈ integralClosure Λ _ :=
      (isIntegral_algHom_iff (awayLiftAlgHom hp) (awayLift_injective hp)).1
        (by rw [awayLiftAlgHom_apply]; exact hx.tower_top)
    rw [h] at hz'
    obtain ⟨a, rfl⟩ := Algebra.mem_bot.1 hz'
    rw [awayLift_algebraMap]
    exact a.property
  · refine fun h ↦ eq_bot_iff.2 fun z hz ↦ ?_
    obtain ⟨k, hk⟩ := exists_pow_smul_awayLift_mem hp z
    have hz' := hz.map (awayLiftAlgHom (Λ := Λ) hp)
    rw [awayLiftAlgHom_apply] at hz'
    have hmem := h _ (isIntegral_trans _ hz') k hk
    refine Algebra.mem_bot.2 ⟨⟨_, hmem⟩, awayLift_injective hp ?_⟩
    rw [awayLift_algebraMap]

/-- **Local–global principle for maximal orders.** A `ℤ`-order in a commutative `ℚ`-algebra is a
maximal order exactly when it is maximal at every prime. -/
theorem isMaximalOrder_iff_forall_isMaximalAt (hΛ : IsOrder ℚ Λ) :
    IsMaximalOrder ℚ Λ ↔ ∀ p : ℕ, p.Prime → IsMaximalAt (p : ℤ) Λ := by
  have := hΛ.finite
  refine ⟨fun h p hp ↦ (isMaximalAt_iff_forall_isIntegral hp.ne_zero).2
    fun x hx _ _ ↦ h.mem_of_isIntegral hx, fun h ↦ ⟨hΛ, fun Γ hΓ _ x hx ↦ ?_⟩⟩
  -- an integral element with a nonzero multiple in `Λ` lies in `Λ`, by induction on the multiple
  have key (n : ℕ) : n ≠ 0 → ∀ y : E, IsIntegral ℤ y → (n : ℤ) • y ∈ Λ → y ∈ Λ := by
    induction n using Nat.recOnMul with
    | zero => exact fun h ↦ absurd rfl h
    | one => exact fun _ y _ hy ↦ by simpa using hy
    | prime p hp =>
      exact fun _ y hy hpy ↦ (isMaximalAt_iff_forall_isIntegral hp.ne_zero).1 (h p hp) y hy 1
        (by simpa using hpy)
    | mul a b iha ihb =>
      refine fun hab y hy hny ↦ iha (left_ne_zero_of_mul hab) y hy
        (ihb (right_ne_zero_of_mul hab) _ (hy.zsmul _) ?_)
      rwa [smul_smul, mul_comm, ← Nat.cast_mul]
  -- some nonzero multiple of `x` lies in `Λ`, since `Λ` spans `E` over `ℚ`
  obtain ⟨⟨t, ht⟩, htx⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ
    (Λ : Set E) x (by rw [hΛ.span_eq_top]; trivial)
  have hspan {y : E} (hy : y ∈ Submodule.span ℤ (Λ : Set E)) : y ∈ Λ := by
    induction hy using Submodule.span_induction with
    | mem _ hy => exact hy
    | zero => exact zero_mem _
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | smul a _ _ h => exact zsmul_mem h a
  replace htx : t • x ∈ Λ := hspan htx
  refine key t.natAbs (Int.natAbs_ne_zero.2 (nonZeroDivisors.ne_zero ht)) x (hΓ.isIntegral hx) ?_
  rcases Int.natAbs_eq t with h | h
  · rwa [← h]
  · rw [h, neg_smul] at htx
    exact neg_mem_iff.1 htx

end Rational

end TauCeti.IntegralOrder
