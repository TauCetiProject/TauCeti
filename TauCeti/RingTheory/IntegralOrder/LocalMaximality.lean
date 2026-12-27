/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.IntegralOrder.Maximal
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Regular.NatCast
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

Maximality at `π` is also a condition on ideals of `O`, when `D` is noetherian, `O` is finite over
`D` and `π` is a nonzerodivisor on `O`. An ideal `J` with `π O ⊆ J` and `J * J ⊆ π J` gives the
overring `π⁻¹ J` of `O`. Conversely, if `B` is a proper `D`-finite overring and `m` is least with
`πᵐ B ⊆ O`, then `S = O + πᵐ⁻¹ B` is a proper overring with `π S ⊆ O`, as in the proof of
Lemma 13 of Bhargava–Shankar–Tsimerman, and `J = π S` is such an ideal. So `O` is maximal at `π`
exactly when `π O` is the only such ideal.

When the base extension is a principal localization `K = D[1/π]`, maximality of a `D`-order
at `π` is equivalent to maximality among orders in its ambient `K`-algebra, even when that
algebra has nilpotents. Its localization is identified using
`Submodule.isLocalizedModule_subtype_of_span_eq_top` and Mathlib's
`isLocalizedModule_iff_isLocalization`.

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
* `TauCeti.IntegralOrder.isMaximalAt_iff_forall_ideal`: for `O` finite over a noetherian `D` and
  `π` a nonzerodivisor on `O`, the ring `O` is maximal at `π` iff every ideal `J ⊇ π O` with
  `J * J ⊆ π J` is `π O`; such ideals `J` are the overrings `π⁻¹ J` of `O` with `π (π⁻¹ J) ⊆ O`.
* `TauCeti.IntegralOrder.isMaximalAt_natCast_iff_forall_ideal`: the same criterion over `ℤ`, for
  a ring finitely generated and torsion-free as an abelian group and `p ≠ 0`.
* `TauCeti.IntegralOrder.isMaximalAt_iff_forall_isIntegral_of_isLocalization`: in any realization
  of `O[1/π]`, a finite `D`-algebra is maximal at `π` exactly when its image contains every
  element integral over `D`.
* `TauCeti.IntegralOrder.isMaximalAt_iff_isMaximalOrder`: for an order over a principal
  localization `K = D[1/π]`, maximality at `π` is equivalent to maximality among `D`-orders.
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

/-- The ideal of `O` attached to a `D`-finite overring `B ⊆ O[1/π]` whose elements all have
denominator dividing `π ^ (n + 1)`: the `a ∈ O` with `a ∈ π O + π ^ (n + 1) B` inside `O[1/π]`. -/
private def overringIdeal (B : Subalgebra O (Localization.Away (algebraMap D O π))) (n : ℕ) :
    Ideal O where
  carrier := {a | ∃ o : O, ∃ b ∈ B, algebraMap O _ a =
    algebraMap O _ (algebraMap D O π) * algebraMap O _ o +
      algebraMap O _ (algebraMap D O π) ^ (n + 1) * b}
  add_mem' := by
    rintro _ _ ⟨o, b, hb, h⟩ ⟨o', b', hb', h'⟩
    exact ⟨o + o', b + b', B.add_mem hb hb', by rw [map_add, h, h', map_add]; ring⟩
  zero_mem' := ⟨0, 0, B.zero_mem, by simp⟩
  smul_mem' := by
    rintro c _ ⟨o, b, hb, h⟩
    exact ⟨c * o, algebraMap O _ c * b, B.mul_mem (B.algebraMap_mem c) hb, by
      rw [smul_eq_mul, map_mul, h, map_mul]; ring⟩

/-- If `O` is maximal at `π`, every ideal `J` with `π O ⊆ J` and `J * J ⊆ π J` is `π O`: otherwise
`π⁻¹ J` is a proper `D`-finite overring of `O` inside `O[1/π]`. -/
private theorem eq_span_of_isMaximalAt [IsNoetherianRing D] [Module.Finite D O]
    (hπ : algebraMap D O π ∈ nonZeroDivisors O) (h : IsMaximalAt π O) {J : Ideal O}
    (hJ : Ideal.span {algebraMap D O π} ≤ J) (hmul : J * J ≤ Ideal.span {algebraMap D O π} * J) :
    J = Ideal.span {algebraMap D O π} := by
  set L := Localization.Away (algebraMap D O π)
  set ι := algebraMap O L
  have hinj : Function.Injective ι := IsLocalization.injective L (Submonoid.powers_le.2 hπ)
  have hu : IsUnit (ι (algebraMap D O π)) := IsLocalization.Away.algebraMap_isUnit _
  -- the overring `π⁻¹ J` of `O`
  let B : Subalgebra O L :=
    { carrier := {x | ∃ j ∈ J, ι (algebraMap D O π) * x = ι j}
      mul_mem' := by
        rintro x y ⟨j, hj, hx⟩ ⟨j', hj', hy⟩
        obtain ⟨t, ht, hjj⟩ := Ideal.mem_span_singleton_mul.1 (hmul (Ideal.mul_mem_mul hj hj'))
        refine ⟨t, ht, hu.mul_left_cancel ?_⟩
        rw [← map_mul ι _ t, hjj, map_mul, ← hx, ← hy]
        ring
      add_mem' := by
        rintro x y ⟨j, hj, hx⟩ ⟨j', hj', hy⟩
        exact ⟨j + j', J.add_mem hj hj', by rw [mul_add, hx, hy, map_add]⟩
      algebraMap_mem' := fun a ↦ ⟨algebraMap D O π * a,
        hJ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)), (map_mul ι _ _).symm⟩ }
  -- `B` lies in the finite `D`-module `π⁻¹ O`
  let f : O →ₗ[D] L := LinearMap.mulLeft D (↑hu.unit⁻¹ : L) ∘ₗ
    (IsScalarTower.toAlgHom D O L).toLinearMap
  have hBf : Subalgebra.toSubmodule (B.restrictScalars D) ≤ LinearMap.range f := by
    rintro x ⟨j, -, hx⟩
    refine ⟨j, ?_⟩
    simp only [f, LinearMap.comp_apply, AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom',
      LinearMap.mulLeft_apply]
    rw [← hx, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
  have : Module.Finite D (Subalgebra.toSubmodule (B.restrictScalars D)) :=
    Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 inferInstance).of_le hBf)
  have hB := h B this
  refine le_antisymm (fun j hj ↦ ?_) hJ
  have hjB : (↑hu.unit⁻¹ : L) * ι j ∈ B :=
    ⟨j, hj, by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩
  rw [hB] at hjB
  obtain ⟨a, ha : ι a = _⟩ := Algebra.mem_bot.1 hjB
  refine Ideal.mem_span_singleton'.2 ⟨a, hinj ?_⟩
  rw [map_mul, mul_comm, ha, ← mul_assoc, IsUnit.mul_val_inv, one_mul]

/-- `π O` is contained in `overringIdeal B n`. -/
private theorem span_le_overringIdeal (B : Subalgebra O (Localization.Away (algebraMap D O π)))
    (n : ℕ) : Ideal.span {algebraMap D O π} ≤ overringIdeal B n :=
  (Ideal.span_singleton_le_iff_mem _).2 ⟨1, 0, B.zero_mem, by simp⟩

/-- If `π ^ (n + 1) B ⊆ O`, then `J = overringIdeal B n` satisfies `J * J ⊆ π J`. -/
private theorem overringIdeal_mul_le (hπ : algebraMap D O π ∈ nonZeroDivisors O)
    (B : Subalgebra O (Localization.Away (algebraMap D O π))) (n : ℕ)
    (hB : ∀ x ∈ B, algebraMap O _ (algebraMap D O π) ^ (n + 1) * x ∈
      Set.range (algebraMap O (Localization.Away (algebraMap D O π)))) :
    overringIdeal B n * overringIdeal B n ≤
      Ideal.span {algebraMap D O π} * overringIdeal B n := by
  set ι := algebraMap O (Localization.Away (algebraMap D O π))
  have hinj : Function.Injective ι := IsLocalization.injective _ (Submonoid.powers_le.2 hπ)
  refine Ideal.mul_le.2 fun a ha a' ha' ↦ ?_
  obtain ⟨o, b, hb, ha⟩ := ha
  obtain ⟨o', b', hb', ha'⟩ := ha'
  -- `a a' = π t` for `t = π o o' + π ^ (n + 1) w`
  have hw : ι o * b' + ι o' * b + ι (algebraMap D O π) ^ n * b * b' ∈ B :=
    B.add_mem (B.add_mem (B.mul_mem (B.algebraMap_mem o) hb')
      (B.mul_mem (B.algebraMap_mem o') hb))
      (B.mul_mem (B.mul_mem (B.pow_mem (B.algebraMap_mem _) n) hb) hb')
  obtain ⟨r, hr⟩ := hB _ hw
  refine Ideal.mem_span_singleton_mul.2
    ⟨algebraMap D O π * o * o' + r, ⟨o * o', _, hw, ?_⟩, hinj ?_⟩
  · rw [map_add, hr, map_mul, map_mul, map_mul]
    ring
  · rw [map_mul, map_mul, ha, ha', map_add, hr, map_mul, map_mul]
    ring

/-- If every ideal `J` with `π O ⊆ J` and `J * J ⊆ π J` is `π O`, then `O` is maximal at `π`. -/
private theorem isMaximalAt_of_forall_ideal (hπ : algebraMap D O π ∈ nonZeroDivisors O)
    (h : ∀ J : Ideal O, Ideal.span {algebraMap D O π} ≤ J →
      J * J ≤ Ideal.span {algebraMap D O π} * J → J = Ideal.span {algebraMap D O π}) :
    IsMaximalAt π O := by
  intro B hB
  set ι := algebraMap O (Localization.Away (algebraMap D O π))
  have hu : IsUnit (ι (algebraMap D O π)) := IsLocalization.Away.algebraMap_isUnit _
  -- `B` is a finite `O`-module, so a single power `π ^ M` clears all its denominators
  have : Module.Finite O (Subalgebra.toSubmodule B) := .of_restrictScalars_finite D O B
  obtain ⟨_, ⟨M, rfl⟩, hM⟩ := FractionalIdeal.isFractional_of_fg
    (S := Submonoid.powers (algebraMap D O π)) (Module.Finite.iff_fg.1 this)
  classical
  -- the least exponent `m` with `π ^ m B ⊆ O`
  have hex : ∃ m : ℕ, ∀ x ∈ B, ι (algebraMap D O π) ^ m * x ∈ Set.range ι := by
    refine ⟨M, fun x hx ↦ ?_⟩
    obtain ⟨a, ha⟩ := hM x hx
    exact ⟨a, by rw [ha, Algebra.smul_def, map_pow]⟩
  have hspec := Nat.find_spec hex
  refine eq_bot_iff.2 fun x hx ↦ Algebra.mem_bot.2 ?_
  cases hm : Nat.find hex with
  | zero =>
    have hx' := hspec x hx
    rwa [hm, pow_zero, one_mul] at hx'
  | succ n =>
    rw [hm] at hspec
    -- some `x₀ ∈ B` has `π ^ n x₀ ∉ O`, by minimality
    obtain ⟨x₀, hx₀, hx₀'⟩ : ∃ x₀ ∈ B, ι (algebraMap D O π) ^ n * x₀ ∉ Set.range ι := by
      simpa using Nat.find_min hex (show n < Nat.find hex by omega)
    -- but `π ^ (n + 1) x₀` lies in `overringIdeal B n = π O`
    obtain ⟨a₀, ha₀⟩ := hspec x₀ hx₀
    have ha₀J : a₀ ∈ overringIdeal B n :=
      ⟨0, x₀, hx₀, by rw [map_zero, mul_zero, zero_add]; exact ha₀⟩
    rw [h _ (span_le_overringIdeal B n) (overringIdeal_mul_le hπ B n hspec)] at ha₀J
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ha₀J
    refine absurd ⟨c, hu.mul_left_cancel ?_⟩ hx₀'
    rw [← map_mul, mul_comm, hc, ha₀, pow_succ]
    ring

/-- **Maximality at `π` in terms of ideals.** Let `D` be noetherian, `O` a finite `D`-algebra and
`π ∈ D` with nonzerodivisor image in `O`. Then `O` is maximal at `π` exactly when every ideal `J`
with `π O ⊆ J` and `J * J ⊆ π J` equals `π O`. Such a `J` gives the overring `π⁻¹ J` of `O` inside
`O[1/π]`, and every `D`-finite overring yields one. -/
theorem isMaximalAt_iff_forall_ideal [IsNoetherianRing D] [Module.Finite D O]
    (hπ : algebraMap D O π ∈ nonZeroDivisors O) :
    IsMaximalAt π O ↔ ∀ J : Ideal O, Ideal.span {algebraMap D O π} ≤ J →
      J * J ≤ Ideal.span {algebraMap D O π} * J → J = Ideal.span {algebraMap D O π} :=
  ⟨fun h _ hJ hmul ↦ eq_span_of_isMaximalAt hπ h hJ hmul, isMaximalAt_of_forall_ideal hπ⟩

/-- **Maximality at `p` in terms of ideals, over `ℤ`.** A commutative ring `A`, finitely generated
and torsion-free as an abelian group, is maximal at `p ≠ 0` exactly when every ideal `J` with
`p A ⊆ J` and `J * J ⊆ p J` equals `p A`. -/
theorem isMaximalAt_natCast_iff_forall_ideal {A : Type*} [CommRing A] [Module.IsTorsionFree ℤ A]
    [Module.Finite ℤ A] {p : ℕ} (hp : p ≠ 0) :
    IsMaximalAt (p : ℤ) A ↔ ∀ J : Ideal A, Ideal.span {(p : A)} ≤ J →
      J * J ≤ Ideal.span {(p : A)} * J → J = Ideal.span {(p : A)} := by
  have : HasUniqueDiv A := Module.isTorsionFree_int_iff_hasUniqueDiv.1 inferInstance
  rw [isMaximalAt_iff_forall_ideal (by simpa using TauCeti.natCast_mem_nonZeroDivisors hp)]
  simp only [map_natCast]

end Definition

section Localization

section

variable {D O E : Type*} [CommRing D] [CommRing O] [CommRing E]
  [Algebra D O] [Algebra O E] [Algebra D E] [IsScalarTower D O E]
  [Module.Finite D O] (π : D) [IsLocalization.Away (algebraMap D O π) E]

/-- In any realization `E` of `O[1/π]`, a finite `D`-algebra `O` is maximal at `π` exactly
when every element of `E` integral over `D` comes from `O`. No injectivity or reducedness
assumption on `O` is required. -/
theorem isMaximalAt_iff_forall_isIntegral_of_isLocalization :
    IsMaximalAt π O ↔ ∀ x : E, IsIntegral D x → x ∈ Set.range (algebraMap O E) := by
  let e := IsLocalization.algEquiv (Submonoid.powers (algebraMap D O π))
    (Localization.Away (algebraMap D O π)) E
  rw [isMaximalAt_iff_integralClosure_eq_bot]
  constructor
  · intro h x hx
    have hx' : IsIntegral O (e.symm x) :=
      (hx.map (e.symm.restrictScalars D).toAlgHom).tower_top
    obtain ⟨a, ha⟩ := Algebra.mem_bot.1 (h.le hx')
    exact ⟨a, by simpa using congrArg e ha⟩
  · intro h
    refine eq_bot_iff.2 fun x hx ↦ ?_
    obtain ⟨a, ha⟩ := h (e x) (isIntegral_trans (e x) (hx.map e.toAlgHom))
    exact Algebra.mem_bot.2 ⟨a, e.injective (by simpa using ha)⟩

end

variable {D K E : Type*} [CommRing D] [CommRing K] [CommRing E]
  [Algebra D K] [Algebra D E] [Algebra K E] [IsScalarTower D K E]
  {π : D} [IsLocalization.Away π K] {Λ : Subalgebra D E}

/-- If `K = D[1/π]` and `Λ` is a `D`-order in a commutative `K`-algebra, then maximality of
`Λ` inside `Λ[1/π]` is equivalent to absence of proper finite overorders in that algebra.
The ambient algebra may have nilpotents. -/
theorem isMaximalAt_iff_isMaximalOrder (hΛ : IsOrder K Λ) :
    IsMaximalAt π Λ ↔ IsMaximalOrder K Λ := by
  have := hΛ.finite
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid Λ (Submonoid.powers π)) E :=
    isLocalizedModule_iff_isLocalization.1
      (Λ.toSubmodule.isLocalizedModule_subtype_of_span_eq_top (Submonoid.powers π)
        hΛ.span_eq_top)
  have : IsLocalization.Away (algebraMap D Λ π) E := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using hloc
  rw [isMaximalAt_iff_forall_isIntegral_of_isLocalization (E := E) π]
  refine ⟨fun h ↦ ⟨hΛ, fun Γ hΓ _ x hx ↦ ?_⟩, fun h x hx ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h x (hΓ.isIntegral hx)
    exact ha ▸ a.property
  · exact ⟨⟨x, h.mem_of_isIntegral hx⟩, rfl⟩

end Localization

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
