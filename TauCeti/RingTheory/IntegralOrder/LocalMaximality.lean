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
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.Localization.Defs

/-!
# Maximality of an order at a prime

Let `D` be a commutative ring, `π ∈ D` and `O` a `D`-algebra. We say that `O` is *maximal at `π`*
if every subring of `O[1/π]` that contains the image of `O` and is finitely generated as a
`D`-module is that image. For `D = ℤ` and `π = p` a prime this is the local maximality of a ring
free of finite rank over `ℤ` used by Davenport–Heilbronn and Bhargava–Shankar–Tsimerman: an
overring of `O` inside `O[1/p]` that is finitely generated as a `ℤ`-module has index a power
of `p`, so maximality at `p` says that `O` has no proper finite overring of `p`-power index.
For a discrete valuation ring `D` with uniformizer `π` it is maximality of a finite `D`-algebra
at `π`.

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

* `TauCeti.IntegralOrder.isMaximalAt_congr`: maximality at `π` is invariant under isomorphisms of
  `D`-algebras.
* `TauCeti.IntegralOrder.isMaximalAt_of_integralClosure_eq_bot` and
  `TauCeti.IntegralOrder.isMaximalAt_iff_integralClosure_eq_bot`: `O` is maximal at `π` if its
  integral closure in `O[1/π]` is `⊥`, and conversely when `O` is finite over `D`.
* `TauCeti.IntegralOrder.isMaximalAt_of_isIntegrallyClosed`: an integrally closed ring is
  maximal at every `π` whose image is a nonzerodivisor.
* `TauCeti.IntegralOrder.isMaximalAt_ringOfIntegers`: the ring of integers of a number field is
  maximal at every nonzero integer.
* `TauCeti.IntegralOrder.isMaximalAt_iff_forall_isIntegral`: for a subring `Λ` of a commutative
  `ℚ`-algebra `E`, finitely generated as an abelian group, and `p ≠ 0`, maximality of `Λ` at `p`
  in terms of elements of `E`.
* `TauCeti.IntegralOrder.IsMaximalOrder.mem_of_isIntegral`: a maximal order in a commutative
  algebra contains every integral element.
* `TauCeti.IntegralOrder.mem_of_isIntegral_of_smul_mem`: if `Λ` is maximal at every prime, an
  element integral over `ℤ` with a nonzero integer multiple in `Λ` lies in `Λ`.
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

/-- **Maximality is invariant under isomorphism.** If `O ≃ₐ[D] O'` and `O` is maximal at `π`, then
so is `O'`: the induced isomorphism `O[1/π] ≃ₐ[D] O'[1/π]` matches their `D`-finite overrings. -/
theorem IsMaximalAt.of_algEquiv {O' : Type*} [CommRing O'] [Algebra D O'] (e : O ≃ₐ[D] O')
    (h : IsMaximalAt π O) : IsMaximalAt π O' := by
  intro B' hB'
  -- the isomorphism `O[1/π] ≃ₐ[D] O'[1/π]` induced by `e`
  let φ := IsLocalization.algEquivOfAlgEquiv (M := .powers (algebraMap D O π))
    (T := .powers (algebraMap D O' π)) (Localization.Away (algebraMap D O π))
    (Localization.Away (algebraMap D O' π)) e (by rw [Submonoid.map_powers, AlgEquiv.commutes])
  have hφ (a : O) : φ (algebraMap O _ a) = algebraMap O' _ (e a) :=
    IsLocalization.algEquivOfAlgEquiv_eq _ a
  -- the image of `B'` in `O[1/π]`, a subalgebra over `O`
  let B : Subalgebra O (Localization.Away (algebraMap D O π)) :=
    { (B'.restrictScalars D).map (φ.symm : _ →ₐ[D] _) with
      algebraMap_mem' := fun a ↦
        ⟨algebraMap O' _ (e a), B'.algebraMap_mem _, by simp [← hφ]⟩ }
  -- `B'.restrictScalars D` is `B'` as a `D`-module, and `B` has the elements of its image
  have : Module.Finite D (B'.restrictScalars D) := hB'
  have : Module.Finite D B :=
    .equiv (N := B) (φ.symm.subalgebraMap (B'.restrictScalars D)).toLinearEquiv
  refine eq_bot_iff.2 fun y hy ↦ ?_
  have hy' : φ.symm y ∈ B := ⟨y, hy, rfl⟩
  rw [h B this] at hy'
  obtain ⟨a, ha⟩ := Algebra.mem_bot.1 hy'
  refine Algebra.mem_bot.2 ⟨e a, ?_⟩
  rw [← hφ, ha, AlgEquiv.apply_symm_apply]

/-- Maximality at `π` is invariant under isomorphisms of `D`-algebras. -/
theorem isMaximalAt_congr {O' : Type*} [CommRing O'] [Algebra D O'] (e : O ≃ₐ[D] O') :
    IsMaximalAt π O ↔ IsMaximalAt π O' :=
  ⟨.of_algEquiv e, .of_algEquiv e.symm⟩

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

/-- Over a `ℚ`-algebra `E`, the localization of a subring `Λ` away from `p ≠ 0`, as a homomorphism
of `Λ`-algebras to `E`. -/
private noncomputable def awayLift {p : ℕ} (hp : p ≠ 0) :
    Localization.Away (algebraMap ℤ Λ p) →ₐ[Λ] E :=
  IsLocalization.Away.liftAlgHom (algebraMap ℤ Λ p) (f := Algebra.ofId Λ E)
    (by simpa using isUnit_natCast_of_ne_zero ℚ (A := E) hp)

private theorem awayLift_injective {p : ℕ} (hp : p ≠ 0) :
    Function.Injective (awayLift (Λ := Λ) hp) :=
  IsLocalization.lift_injective_of_injective _ fun a b hab ↦ by
    simp only [AlgHom.toRingHom_eq_coe, Algebra.toRingHom_ofId, Subalgebra.algebraMap_apply] at hab
    exact Subtype.val_injective hab

/-- An element `x` of `E` comes from `Λ[1/p]` exactly when `pᵏ x ∈ Λ` for some `k`. -/
private theorem mem_range_awayLift_iff {p : ℕ} (hp : p ≠ 0) {x : E} :
    x ∈ Set.range (awayLift (Λ := Λ) hp) ↔ ∃ k : ℕ, (p ^ k : ℤ) • x ∈ Λ := by
  refine (IsLocalization.mem_range_lift_iff _).trans ⟨?_, fun ⟨k, hk⟩ ↦
    ⟨⟨_, k, rfl⟩, ⟨_, hk⟩, by simp [zsmul_eq_mul]⟩⟩
  rintro ⟨⟨_, k, rfl⟩, a, ha⟩
  refine ⟨k, ?_⟩
  simp only [AlgHom.toRingHom_eq_coe, Algebra.toRingHom_ofId, Subalgebra.algebraMap_apply,
    algebraMap_int_eq, map_natCast, SubmonoidClass.coe_pow, SubringClass.coe_natCast] at ha
  have hx : (p ^ k : ℤ) • x = a := by
    rw [zsmul_eq_mul, ha, Int.cast_pow, Int.cast_natCast]
  exact hx ▸ a.property

/-- **Maximality at `p` inside a `ℚ`-algebra.** Let `Λ` be a subring of a commutative `ℚ`-algebra
`E`, finitely generated as an abelian group, and `p ≠ 0`. Then `Λ` is maximal at `p` exactly when
every element `x ∈ E` integral over `ℤ` with `pᵏ x ∈ Λ` for some `k` lies in `Λ`. -/
theorem isMaximalAt_iff_forall_isIntegral [Module.Finite ℤ Λ] {p : ℕ} (hp : p ≠ 0) :
    IsMaximalAt (p : ℤ) Λ ↔
      ∀ x : E, IsIntegral ℤ x → ∀ k : ℕ, (p ^ k : ℤ) • x ∈ Λ → x ∈ Λ := by
  rw [isMaximalAt_iff_integralClosure_eq_bot]
  constructor
  · intro h x hx k hk
    obtain ⟨z, rfl⟩ := (mem_range_awayLift_iff hp).2 ⟨k, hk⟩
    have hz' : z ∈ integralClosure Λ _ :=
      (isIntegral_algHom_iff (awayLift hp) (awayLift_injective hp)).1 hx.tower_top
    rw [h] at hz'
    obtain ⟨a, rfl⟩ := Algebra.mem_bot.1 hz'
    rw [AlgHom.commutes]
    exact a.property
  · refine fun h ↦ eq_bot_iff.2 fun z hz ↦ ?_
    obtain ⟨k, hk⟩ := (mem_range_awayLift_iff hp).1 ⟨z, rfl⟩
    have hmem := h _ (isIntegral_trans _ (hz.map (awayLift (Λ := Λ) hp))) k hk
    refine Algebra.mem_bot.2 ⟨⟨_, hmem⟩, awayLift_injective hp ?_⟩
    rw [AlgHom.commutes, Subalgebra.algebraMap_apply]

/-- **Clearing denominators prime by prime.** If `Λ` is a subring of a commutative `ℚ`-algebra
`E`, finitely generated as an abelian group and maximal at every prime, then every element `y ∈ E`
integral over `ℤ` with `n • y ∈ Λ` for some integer `n ≠ 0` lies in `Λ`. -/
theorem mem_of_isIntegral_of_smul_mem [Module.Finite ℤ Λ]
    (h : ∀ p : ℕ, p.Prime → IsMaximalAt (p : ℤ) Λ) {n : ℤ} (hn : n ≠ 0) {y : E}
    (hy : IsIntegral ℤ y) (hny : n • y ∈ Λ) : y ∈ Λ := by
  -- reduce to `n = |n|`, a natural number, and induct on its prime factorization
  replace hny : (n.natAbs : ℤ) • y ∈ Λ := by
    rcases Int.natAbs_eq n with hn' | hn'
    · rwa [← hn']
    · rwa [hn', neg_smul, neg_mem_iff] at hny
  replace hn := Int.natAbs_ne_zero.2 hn
  generalize n.natAbs = m at hn hny
  induction m using Nat.recOnMul generalizing y with
  | zero => exact absurd rfl hn
  | one => simpa using hny
  | prime p hp =>
    exact (isMaximalAt_iff_forall_isIntegral hp.ne_zero).1 (h p hp) y hy 1 (by simpa using hny)
  | mul a b iha ihb =>
    refine iha hy (left_ne_zero_of_mul hn) (ihb (hy.zsmul _) (right_ne_zero_of_mul hn) ?_)
    rwa [smul_smul, mul_comm, ← Nat.cast_mul]

/-- **Local–global principle for maximal orders.** A `ℤ`-order in a commutative `ℚ`-algebra is a
maximal order exactly when it is maximal at every prime. -/
theorem isMaximalOrder_iff_forall_isMaximalAt (hΛ : IsOrder ℚ Λ) :
    IsMaximalOrder ℚ Λ ↔ ∀ p : ℕ, p.Prime → IsMaximalAt (p : ℤ) Λ := by
  have := hΛ.finite
  refine ⟨fun h p hp ↦ (isMaximalAt_iff_forall_isIntegral hp.ne_zero).2
    fun x hx _ _ ↦ h.mem_of_isIntegral hx, fun h ↦ ⟨hΛ, fun Γ hΓ _ x hx ↦ ?_⟩⟩
  -- some nonzero multiple of `x` lies in `Λ`, since `Λ` spans `E` over `ℚ`
  obtain ⟨⟨t, ht⟩, htx⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ
    (Λ : Set E) x (by rw [hΛ.span_eq_top]; trivial)
  replace htx : t • x ∈ Λ := by
    rwa [← Subalgebra.coe_toSubmodule, Submodule.span_eq, Subalgebra.mem_toSubmodule] at htx
  exact mem_of_isIntegral_of_smul_mem h (nonZeroDivisors.ne_zero ht) (hΓ.isIntegral hx) htx

end Rational

end TauCeti.IntegralOrder
