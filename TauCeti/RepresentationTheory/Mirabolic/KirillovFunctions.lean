/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.Topology.Algebra.Support
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
public import TauCeti.LinearAlgebra.End.Exp
public import TauCeti.NumberTheory.Padics.UnitsCharacter
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Subrepresentation
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Kirillov function spaces of the mirabolic group

Let `P = P(ℚ_p)` be the mirabolic group of matrices `(a b; 0 1)`, realised as the affine group
`TauCeti.AffineGroup ℚ_[p]`, and let `Γ = ℤ_pˣ`. Let `X` be an `L`-module with an `L`-linear action
`σ` of `Γ`. A function `φ : ℚ_pˣ → X` is `Γ`-equivariant when `φ (a x) = σ_a (φ x)` for `a ∈ ℤ_pˣ`.
Following Dospinescu and Le Bras, put

* `LP(ℚ_pˣ, X)^Γ` (`Representation.kirillovFunctions σ`): the `Γ`-equivariant functions whose
  support has compact closure in `ℚ_p`, so that `0` may be a limit point of the support;
* `LP_c(ℚ_pˣ, X)^Γ` (`Representation.compactKirillovFunctions σ`): those with compact support in
  `ℚ_pˣ`.

Since `ℚ_pˣ = ⋃_j p^j ℤ_pˣ`, a `Γ`-equivariant function is determined by its values at the powers
`p^j`, and every family of values occurs (`Representation.kirillovExtension`). The first condition
says that these values vanish for `j ≪ 0`, the second that only finitely many are nonzero, so that
evaluation identifies `LP_c(ℚ_pˣ, X)^Γ` with `⊕_{j ∈ ℤ} X`.

The group `P` acts on functions through an action `τ` of the additive group of `ℚ_p` on `X`, by
`((a b; 0 1) φ)(x) = τ(b x) (φ (a x))` (`Representation.kirillovAction τ`). When `τ` is
compatible with `σ`, in the sense that `σ_a τ(y) = τ(a y) σ_a`, both function spaces are
`P`-stable. In the Kirillov model of a representation of `GL₂(ℚ_p)`, `X` is a module over
`L_∞[[t]]` with a semilinear action of `Γ` on which `t` is locally nilpotent, and
`τ(y) = ε(y) e^{t y}` for the additive character `ε` of `ℚ_p` attached to a compatible system of
`p`-power roots of unity; the exponential is a finite sum at each vector
(`AddChar.kirillovTwist`).

## Main definitions

* `Representation.kirillovFunctions σ` and `Representation.compactKirillovFunctions σ`: the spaces
  `LP(ℚ_pˣ, X)^Γ ⊇ LP_c(ℚ_pˣ, X)^Γ`.
* `Representation.kirillovExtension σ f`: the `Γ`-equivariant function with value `f j` at `p^j`.
* `Representation.compactKirillovFunctionsEquiv σ`: evaluation at the powers of `p`,
  `LP_c(ℚ_pˣ, X)^Γ ≃ ⊕_{j ∈ ℤ} X`.
* `Representation.kirillovAction τ`: the action `φ ↦ (x ↦ τ(b x) (φ (a x)))` of `P` on all
  functions `ℚ_pˣ → X`, defined for the affine group of any commutative ring.
* `Representation.kirillovSubrep` and `Representation.compactKirillovSubrep`: the two function
  spaces as subrepresentations of `kirillovAction τ`.
* `Representation.kirillovMap` and `Representation.compactKirillovMap`: the `P`-equivariant maps
  induced by a map of coefficients commuting with `σ` and `τ`.
* `AddChar.kirillovTwist ε t ht`: the action `y ↦ ε(y) e^{t y}` of `ℚ_p` (or of any commutative
  semiring `F` with an additive character `ε`) on a module over `K` on which `t ∈ K` is locally
  nilpotent.

## Main results

* `Representation.kirillovExtension_eq`: a `Γ`-equivariant function is the equivariant extension
  of its values at the powers of `p`; hence `Representation.ext_of_mem_kirillovFunctions`.
* `Representation.support_kirillovExtension`: the support of an equivariant extension is the union
  of the shells `p^j ℤ_pˣ` with `f j ≠ 0`.
* `Representation.mem_kirillovFunctions_iff_bddBelow` and
  `Representation.mem_compactKirillovFunctions_iff_finite`: the support conditions in terms of the
  values `φ (p^j)`.
* `Representation.compactKirillovFunctions_lt_kirillovFunctions`: `LP_c ⊊ LP` when `X ≠ 0`.
* `Representation.compactKirillovSubrep_le_kirillovSubrep`: `LP_c ⊆ LP` is an inclusion of
  `P`-representations.
* `AddChar.kirillovTwist_apply_eq_sum`: `ε(y) e^{t y}` is the truncated exponential series at a
  vector killed by `t^k`.
* `AddChar.apply_kirillovTwist_apply`: `ε(y) e^{t y}` is compatible with a `Γ`-action that
  multiplies `t` and the argument of `ε` by the cyclotomic character, so it defines the action of
  `P` on `LP` and `LP_c`; `AddChar.map_kirillovTwist_apply`: it commutes with linear maps over
  `K`.

## References

* G. Dospinescu, A.-C. Le Bras, *Revêtements du demi-plan de Drinfeld et correspondance de
  Langlands p-adique*, Ann. of Math. 186 (2017), §7.3.
* P. Colmez, *Représentations de `GL₂(ℚ_p)` et `(φ, Γ)`-modules*, Astérisque 330 (2010), §VI.
-/

public noncomputable section

open Function Multiplicative SemidirectProduct TauCeti

namespace Representation

variable {p : ℕ} [Fact p.Prime] {L X : Type*} [CommSemiring L] [AddCommMonoid X] [Module L X]

/-! ### `Γ`-equivariant functions on `ℚ_pˣ` -/

section Functions

variable (σ : Representation L ℤ_[p]ˣ X)

/-- **The space `LP(ℚ_pˣ, X)^Γ`.** The functions `φ : ℚ_pˣ → X` with `φ (a x) = σ_a (φ x)` for
`a ∈ ℤ_pˣ` whose support has compact closure in `ℚ_p`; `0` may be a limit point of the support. -/
def kirillovFunctions : Submodule L (ℚ_[p]ˣ → X) where
  carrier := {φ | (∀ (a : ℤ_[p]ˣ) (x : ℚ_[p]ˣ), φ (padicIntUnitsInclusion p a * x) = σ a (φ x)) ∧
    IsCompact (closure (((↑) : ℚ_[p]ˣ → ℚ_[p]) '' support φ))}
  zero_mem' := ⟨fun _ _ ↦ by simp, by simp⟩
  add_mem' {φ ψ} hφ hψ := ⟨fun a x ↦ by simp [hφ.1 a x, hψ.1 a x],
    (hφ.2.union hψ.2).closure_of_subset <| ((Set.image_mono (support_add φ ψ)).trans
      (Set.image_union _ _ _).subset).trans (Set.union_subset_union subset_closure subset_closure)⟩
  smul_mem' c φ hφ := ⟨fun a x ↦ by simp [hφ.1 a x],
    hφ.2.closure_of_subset <| (Set.image_mono (support_const_smul_subset c φ)).trans
      subset_closure⟩

/-- **The space `LP_c(ℚ_pˣ, X)^Γ`.** The functions `φ : ℚ_pˣ → X` with `φ (a x) = σ_a (φ x)` for
`a ∈ ℤ_pˣ` with compact support in `ℚ_pˣ`. -/
def compactKirillovFunctions : Submodule L (ℚ_[p]ˣ → X) where
  carrier := {φ | (∀ (a : ℤ_[p]ˣ) (x : ℚ_[p]ˣ), φ (padicIntUnitsInclusion p a * x) = σ a (φ x)) ∧
    HasCompactSupport φ}
  zero_mem' := ⟨fun _ _ ↦ by simp, HasCompactSupport.zero⟩
  add_mem' {φ ψ} hφ hψ := ⟨fun a x ↦ by simp [hφ.1 a x, hψ.1 a x], hφ.2.add hψ.2⟩
  smul_mem' c φ hφ := ⟨fun a x ↦ by simp [hφ.1 a x], hφ.2.mono (support_const_smul_subset c φ)⟩

variable {σ}

/-- Membership in `LP(ℚ_pˣ, X)^Γ`: `Γ`-equivariance and compact closure of the support in
`ℚ_p`. -/
theorem mem_kirillovFunctions_iff {φ : ℚ_[p]ˣ → X} :
    φ ∈ σ.kirillovFunctions ↔
      (∀ (a : ℤ_[p]ˣ) (x : ℚ_[p]ˣ), φ (padicIntUnitsInclusion p a * x) = σ a (φ x)) ∧
        IsCompact (closure (((↑) : ℚ_[p]ˣ → ℚ_[p]) '' support φ)) :=
  Iff.rfl

/-- Membership in `LP_c(ℚ_pˣ, X)^Γ`: `Γ`-equivariance and compact support in `ℚ_pˣ`. -/
theorem mem_compactKirillovFunctions_iff {φ : ℚ_[p]ˣ → X} :
    φ ∈ σ.compactKirillovFunctions ↔
      (∀ (a : ℤ_[p]ˣ) (x : ℚ_[p]ˣ), φ (padicIntUnitsInclusion p a * x) = σ a (φ x)) ∧
        HasCompactSupport φ :=
  Iff.rfl

variable (σ) in
/-- **The equivariant extension of shell values.** The `Γ`-equivariant function on `ℚ_pˣ` with value
`f j` at `p^j`: it sends `x = p^{v(x)} u`, `u ∈ ℤ_pˣ`, to `σ_u (f (v(x)))`. -/
def kirillovExtension (f : ℤ → X) (x : ℚ_[p]ˣ) : X :=
  σ (padicUnitPart p x) (f (x : ℚ_[p]).valuation)

theorem kirillovExtension_apply (f : ℤ → X) (x : ℚ_[p]ˣ) :
    σ.kirillovExtension f x = σ (padicUnitPart p x) (f (x : ℚ_[p]).valuation) :=
  (rfl)

/-- The equivariant extension of `f` takes the value `f j` at `p^j`. -/
@[simp]
theorem kirillovExtension_padicPrimeUnit_zpow (f : ℤ → X) (j : ℤ) :
    σ.kirillovExtension f (padicPrimeUnit p ^ j) = f j := by
  simp [kirillovExtension_apply]

/-- The equivariant extension is `Γ`-equivariant. -/
@[simp]
theorem kirillovExtension_padicIntUnitsInclusion_mul (f : ℤ → X) (a : ℤ_[p]ˣ) (x : ℚ_[p]ˣ) :
    σ.kirillovExtension f (padicIntUnitsInclusion p a * x) = σ a (σ.kirillovExtension f x) := by
  rw [kirillovExtension_apply, kirillovExtension_apply, valuation_coe_padicIntUnitsInclusion_mul,
    map_mul, padicUnitPart_padicIntUnitsInclusion, map_mul, _root_.mul_apply_eq_comp]

/-- **A `Γ`-equivariant function is determined by its values at the powers of `p`.** It is the
equivariant extension of the family `φ (p^j)`. -/
theorem kirillovExtension_eq {φ : ℚ_[p]ˣ → X}
    (hφ : ∀ (a : ℤ_[p]ˣ) (x : ℚ_[p]ˣ), φ (padicIntUnitsInclusion p a * x) = σ a (φ x)) :
    σ.kirillovExtension (fun j ↦ φ (padicPrimeUnit p ^ j)) = φ := funext fun x ↦ by
  have := hφ (padicUnitPart p x) (padicPrimeUnit p ^ (x : ℚ_[p]).valuation)
  rwa [mul_comm, padicPrimeUnit_zpow_mul_padicIntUnitsInclusion_padicUnitPart, eq_comm] at this

/-- Two functions in `LP(ℚ_pˣ, X)^Γ` with the same values at the powers of `p` are equal. -/
theorem ext_of_mem_kirillovFunctions {φ ψ : ℚ_[p]ˣ → X} (hφ : φ ∈ σ.kirillovFunctions)
    (hψ : ψ ∈ σ.kirillovFunctions)
    (h : ∀ j : ℤ, φ (padicPrimeUnit p ^ j) = ψ (padicPrimeUnit p ^ j)) :
    φ = ψ := by
  rw [← kirillovExtension_eq hφ.1, ← kirillovExtension_eq hψ.1, funext h]

/-- The support of the equivariant extension of `f` consists of the shells `p^j ℤ_pˣ` with
`f j ≠ 0`. -/
theorem support_kirillovExtension (f : ℤ → X) :
    support (σ.kirillovExtension f) = (fun x : ℚ_[p]ˣ ↦ (x : ℚ_[p]).valuation) ⁻¹' support f := by
  ext x
  rw [mem_support, Set.mem_preimage, mem_support, kirillovExtension_apply, not_iff_not]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  rw [← inv_self_apply σ (padicUnitPart p x) (f _), h, map_zero]

/-- The equivariant extension of `f` lies in `LP(ℚ_pˣ, X)^Γ` exactly when `f j = 0` for `j ≪ 0`. -/
theorem kirillovExtension_mem_kirillovFunctions_iff (f : ℤ → X) :
    σ.kirillovExtension f ∈ σ.kirillovFunctions ↔ BddBelow (support f) := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  refine ⟨fun h ↦ ?_, fun ⟨N, hN⟩ ↦ ⟨kirillovExtension_padicIntUnitsInclusion_mul f, ?_⟩⟩
  · -- The values `‖p ^ j‖ = p ^ (-j)` on the support are bounded, so `j` is bounded below.
    obtain ⟨R, hR⟩ := h.2.isBounded.exists_norm_le
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R hp
    refine ⟨-n, fun j hj ↦ le_of_not_gt fun hjn ↦ ?_⟩
    have hmem : ((padicPrimeUnit p ^ j : ℚ_[p]ˣ) : ℚ_[p]) ∈
        ((↑) : ℚ_[p]ˣ → ℚ_[p]) '' support (σ.kirillovExtension f) :=
      ⟨_, by simpa using hj, rfl⟩
    have hle := hR _ (subset_closure hmem)
    rw [Units.val_zpow_eq_zpow_val, coe_padicPrimeUnit, Padic.norm_p_zpow] at hle
    have hlt : (p : ℝ) ^ (n : ℤ) < (p : ℝ) ^ (-j) := zpow_lt_zpow_right₀ hp (by omega)
    rw [zpow_natCast] at hlt
    linarith
  · -- The support lies in the closed ball of radius `p ^ (-N)`.
    refine (isCompact_closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-N))).closure_of_subset ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, Padic.norm_eq_zpow_neg_valuation x.ne_zero]
    exact zpow_le_zpow_right₀ hp.le (neg_le_neg (hN ((support_kirillovExtension f).subset hx)))

/-- The equivariant extension of `f` lies in `LP_c(ℚ_pˣ, X)^Γ` exactly when `f` has finite
support. -/
theorem kirillovExtension_mem_compactKirillovFunctions_iff (f : ℤ → X) :
    σ.kirillovExtension f ∈ σ.compactKirillovFunctions ↔ (support f).Finite := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨kirillovExtension_padicIntUnitsInclusion_mul f, ?_⟩⟩
  · -- The valuation is continuous with discrete values, so it takes finitely many values on the
    -- compact support.
    refine ((h.2.isCompact.image Padic.continuous_valuation_units).finite_of_discrete).subset
      fun j hj ↦ ⟨padicPrimeUnit p ^ j, subset_tsupport _ (by simpa using hj), by simp⟩
  · -- The support lies in the finite union of the compact shells `p^j ℤ_pˣ`, `f j ≠ 0`.
    refine HasCompactSupport.intro (K := ⋃ j ∈ support f,
      Set.range fun u ↦ padicPrimeUnit p ^ j * padicIntUnitsInclusion p u)
      (h.isCompact_biUnion fun j _ ↦ isCompact_range
        (continuous_const.mul (padicIntUnitsInclusion p).continuous)) fun x hx ↦ ?_
    by_contra hx'
    exact hx (Set.mem_biUnion ((support_kirillovExtension f).subset hx')
      ⟨padicUnitPart p x, padicPrimeUnit_zpow_mul_padicIntUnitsInclusion_padicUnitPart x⟩)

/-- **The support condition of `LP(ℚ_pˣ, X)^Γ`.** A `Γ`-equivariant function lies in
`LP(ℚ_pˣ, X)^Γ` exactly when its values at `p^j` vanish for `j ≪ 0`. -/
theorem mem_kirillovFunctions_iff_bddBelow {φ : ℚ_[p]ˣ → X} :
    φ ∈ σ.kirillovFunctions ↔
      (∀ (a : ℤ_[p]ˣ) (x : ℚ_[p]ˣ), φ (padicIntUnitsInclusion p a * x) = σ a (φ x)) ∧
        BddBelow (support fun j : ℤ ↦ φ (padicPrimeUnit p ^ j)) := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hφ, h⟩ ↦ ?_⟩
  · rw [← kirillovExtension_mem_kirillovFunctions_iff (σ := σ), kirillovExtension_eq h.1]
    exact h
  · rwa [← kirillovExtension_mem_kirillovFunctions_iff (σ := σ), kirillovExtension_eq hφ] at h

/-- **The support condition of `LP_c(ℚ_pˣ, X)^Γ`.** A `Γ`-equivariant function lies in
`LP_c(ℚ_pˣ, X)^Γ` exactly when only finitely many of its values at the powers of `p` are nonzero. -/
theorem mem_compactKirillovFunctions_iff_finite {φ : ℚ_[p]ˣ → X} :
    φ ∈ σ.compactKirillovFunctions ↔
      (∀ (a : ℤ_[p]ˣ) (x : ℚ_[p]ˣ), φ (padicIntUnitsInclusion p a * x) = σ a (φ x)) ∧
        (support fun j : ℤ ↦ φ (padicPrimeUnit p ^ j)).Finite := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hφ, h⟩ ↦ ?_⟩
  · rw [← kirillovExtension_mem_compactKirillovFunctions_iff (σ := σ),
      kirillovExtension_eq h.1]
    exact h
  · rwa [← kirillovExtension_mem_compactKirillovFunctions_iff (σ := σ),
      kirillovExtension_eq hφ] at h

variable (σ)

/-- `LP_c(ℚ_pˣ, X)^Γ ⊆ LP(ℚ_pˣ, X)^Γ`. -/
theorem compactKirillovFunctions_le_kirillovFunctions :
    σ.compactKirillovFunctions ≤ σ.kirillovFunctions := fun _ h ↦
  have h := mem_compactKirillovFunctions_iff_finite.1 h
  mem_kirillovFunctions_iff_bddBelow.2 ⟨h.1, h.2.bddBelow⟩

/-- **`LP_c(ℚ_pˣ, X)^Γ ⊊ LP(ℚ_pˣ, X)^Γ` as soon as `X ≠ 0`.** For `v ≠ 0`, the equivariant
extension of the family equal to `v` at every `j ≥ 0` and to `0` at every `j < 0` has support with
closure `ℤ_p ∖ {0} ∪ {0}`, compact in `ℚ_p` but not in `ℚ_pˣ`. -/
theorem compactKirillovFunctions_lt_kirillovFunctions [Nontrivial X] :
    σ.compactKirillovFunctions < σ.kirillovFunctions := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hsupp : support (fun j : ℤ ↦ if 0 ≤ j then v else 0) = Set.Ici 0 := by
    ext j
    simp [hv]
  refine lt_of_le_of_ne (compactKirillovFunctions_le_kirillovFunctions σ) fun h ↦ ?_
  have hmem := (kirillovExtension_mem_kirillovFunctions_iff (σ := σ) _).2 (hsupp ▸ bddBelow_Ici)
  rw [← h, kirillovExtension_mem_compactKirillovFunctions_iff, hsupp] at hmem
  exact Set.Ici_infinite 0 hmem

/-- **`LP_c(ℚ_pˣ, X)^Γ ≅ ⊕_{j ∈ ℤ} X`.** Evaluation at the powers `p^j` identifies the compactly
supported Kirillov functions with the finitely supported families indexed by `ℤ`; the inverse is
the equivariant extension (`Representation.coe_compactKirillovFunctionsEquiv_symm_apply`). -/
def compactKirillovFunctionsEquiv : σ.compactKirillovFunctions ≃ₗ[L] (ℤ →₀ X) where
  toFun φ := Finsupp.ofSupportFinite (fun j ↦ (φ : ℚ_[p]ˣ → X) (padicPrimeUnit p ^ j))
    (mem_compactKirillovFunctions_iff_finite.1 φ.property).2
  map_add' φ ψ := by
    ext j
    simp [Finsupp.ofSupportFinite_coe]
  map_smul' c φ := by
    ext j
    simp [Finsupp.ofSupportFinite_coe]
  invFun f := ⟨σ.kirillovExtension f,
    (kirillovExtension_mem_compactKirillovFunctions_iff f).2
      (Finsupp.fun_support_eq f ▸ f.support.finite_toSet)⟩
  left_inv φ := Subtype.ext <| by
    simpa [Finsupp.ofSupportFinite_coe] using
      kirillovExtension_eq φ.property.1
  right_inv f := by
    ext j
    simp [Finsupp.ofSupportFinite_coe]

/-- The coordinates of `φ ∈ LP_c(ℚ_pˣ, X)^Γ` are its values at the powers of `p`. -/
@[simp]
theorem compactKirillovFunctionsEquiv_apply (φ : σ.compactKirillovFunctions) (j : ℤ) :
    σ.compactKirillovFunctionsEquiv φ j = (φ : ℚ_[p]ˣ → X) (padicPrimeUnit p ^ j) :=
  (rfl)

/-- The function with coordinates `f` is the equivariant extension of `f`. -/
@[simp]
theorem coe_compactKirillovFunctionsEquiv_symm_apply (f : ℤ →₀ X) :
    ((σ.compactKirillovFunctionsEquiv.symm f : σ.compactKirillovFunctions) : ℚ_[p]ˣ → X) =
      σ.kirillovExtension f :=
  (rfl)

end Functions

/-! ### The action of the mirabolic group -/

section Action

/-- **The Kirillov action of the affine group.** For a commutative ring `F` and an action `τ` of
the additive group of `F` on `X`, the matrix `(a b; 0 1)` sends `φ : Fˣ → X` to
`x ↦ τ(b x) (φ (a x))`. For `F = ℚ_p` this is the action of `P(ℚ_p)`. -/
def kirillovAction {F : Type*} [CommRing F] (τ : Representation L (Multiplicative F) X) :
    Representation L (AffineGroup F) (Fˣ → X) where
  toFun g :=
    { toFun φ x := τ (ofAdd (g.left.toAdd * x)) (φ (g.right * x))
      map_add' φ ψ := funext fun x ↦ map_add _ _ _
      map_smul' c φ := funext fun x ↦ map_smul _ _ _ }
  map_one' := by
    ext φ x
    simp
  map_mul' g h := by
    ext φ x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, _root_.mul_apply_eq_comp, mul_left, mul_right,
      toAdd_mul, affineAction_apply_toAdd, Units.val_mul]
    rw [← _root_.mul_apply_eq_comp (τ _), ← map_mul, ← ofAdd_add]
    congr 2
    · congr 1
      ring
    · rw [mul_left_comm, mul_assoc]

@[simp]
theorem kirillovAction_apply_apply {F : Type*} [CommRing F]
    (τ : Representation L (Multiplicative F) X) (g : AffineGroup F) (φ : Fˣ → X) (x : Fˣ) :
    kirillovAction τ g φ x = τ (ofAdd (g.left.toAdd * x)) (φ (g.right * x)) :=
  (rfl)

variable (σ : Representation L ℤ_[p]ˣ X) {τ : Representation L (Multiplicative ℚ_[p]) X}
  (h : ∀ (a : ℤ_[p]ˣ) (y : ℚ_[p]) (v : X),
    σ a (τ (ofAdd y) v) = τ (ofAdd (((a : ℤ_[p]) : ℚ_[p]) * y)) (σ a v))

include h in
/-- The Kirillov action preserves `Γ`-equivariance when `σ_a τ(y) = τ(a y) σ_a`. -/
private theorem kirillovAction_apply_padicIntUnitsInclusion_mul (g : AffineGroup ℚ_[p])
    {φ : ℚ_[p]ˣ → X}
    (hφ : ∀ (a : ℤ_[p]ˣ) (x : ℚ_[p]ˣ), φ (padicIntUnitsInclusion p a * x) = σ a (φ x))
    (a : ℤ_[p]ˣ) (x : ℚ_[p]ˣ) :
    kirillovAction τ g φ (padicIntUnitsInclusion p a * x) = σ a (kirillovAction τ g φ x) := by
  rw [kirillovAction_apply_apply, kirillovAction_apply_apply, h, ← hφ, Units.val_mul,
    coe_padicIntUnitsInclusion_apply, mul_left_comm g.left.toAdd, mul_left_comm g.right]

/-- The support of the translate `g φ` lies in `g.right⁻¹` times the support of `φ`. -/
private theorem support_kirillovAction_apply_subset (g : AffineGroup ℚ_[p]) (φ : ℚ_[p]ˣ → X) :
    support (kirillovAction τ g φ) ⊆ support (φ ∘ (g.right * ·)) := fun x hx ↦ by
  simp only [mem_support, comp_apply] at hx ⊢
  exact fun h0 ↦ hx (by simp [h0])

include h in
/-- **`LP(ℚ_pˣ, X)^Γ` is `P`-stable.** -/
theorem kirillovAction_apply_mem_kirillovFunctions (g : AffineGroup ℚ_[p]) {φ : ℚ_[p]ˣ → X}
    (hφ : φ ∈ σ.kirillovFunctions) : kirillovAction τ g φ ∈ σ.kirillovFunctions := by
  refine ⟨kirillovAction_apply_padicIntUnitsInclusion_mul σ h g hφ.1, ?_⟩
  refine (hφ.2.image (continuous_const.mul continuous_id
    (f := fun _ : ℚ_[p] ↦ ((g.right⁻¹ : ℚ_[p]ˣ) : ℚ_[p])))).closure_of_subset ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨_, subset_closure ⟨_, support_kirillovAction_apply_subset g φ hx, rfl⟩, ?_⟩
  simp

include h in
/-- **`LP_c(ℚ_pˣ, X)^Γ` is `P`-stable.** -/
theorem kirillovAction_apply_mem_compactKirillovFunctions (g : AffineGroup ℚ_[p])
    {φ : ℚ_[p]ˣ → X} (hφ : φ ∈ σ.compactKirillovFunctions) :
    kirillovAction τ g φ ∈ σ.compactKirillovFunctions :=
  ⟨kirillovAction_apply_padicIntUnitsInclusion_mul σ h g hφ.1,
    (hφ.2.comp_homeomorph (Homeomorph.mulLeft g.right)).mono
      (support_kirillovAction_apply_subset g φ)⟩

/-- **`LP(ℚ_pˣ, X)^Γ` as a representation of `P(ℚ_p)`**, for an action `τ` of `ℚ_p` with
`σ_a τ(y) = τ(a y) σ_a`. -/
def kirillovSubrep : Subrepresentation (kirillovAction τ) where
  toSubmodule := σ.kirillovFunctions
  apply_mem_toSubmodule g _ hφ := kirillovAction_apply_mem_kirillovFunctions σ h g hφ

/-- **`LP_c(ℚ_pˣ, X)^Γ` as a representation of `P(ℚ_p)`**, for an action `τ` of `ℚ_p` with
`σ_a τ(y) = τ(a y) σ_a`. -/
def compactKirillovSubrep : Subrepresentation (kirillovAction τ) where
  toSubmodule := σ.compactKirillovFunctions
  apply_mem_toSubmodule g _ hφ := kirillovAction_apply_mem_compactKirillovFunctions σ h g hφ

@[simp]
theorem toSubmodule_kirillovSubrep : (σ.kirillovSubrep h).toSubmodule = σ.kirillovFunctions :=
  (rfl)

@[simp]
theorem toSubmodule_compactKirillovSubrep :
    (σ.compactKirillovSubrep h).toSubmodule = σ.compactKirillovFunctions :=
  (rfl)

/-- **`LP_c(ℚ_pˣ, X)^Γ ⊆ LP(ℚ_pˣ, X)^Γ` is an inclusion of `P`-representations.** -/
theorem compactKirillovSubrep_le_kirillovSubrep :
    σ.compactKirillovSubrep h ≤ σ.kirillovSubrep h :=
  compactKirillovFunctions_le_kirillovFunctions σ

/-! ### Functoriality in the coefficients -/

variable {X' : Type*} [AddCommMonoid X'] [Module L X']
  {τ' : Representation L (Multiplicative ℚ_[p]) X'}

variable {σ' : Representation L ℤ_[p]ˣ X'} {f : X →ₗ[L] X'}
  (hfσ : ∀ (a : ℤ_[p]ˣ) (v : X), f (σ a v) = σ' a (f v))

include hfσ in
/-- A `Γ`-equivariant map of coefficients maps `LP(ℚ_pˣ, X)^Γ` into `LP(ℚ_pˣ, X')^Γ`. -/
theorem comp_mem_kirillovFunctions {φ : ℚ_[p]ˣ → X} (hφ : φ ∈ σ.kirillovFunctions) :
    f ∘ φ ∈ σ'.kirillovFunctions :=
  ⟨fun a x ↦ by simp [hφ.1 a x, hfσ], hφ.2.closure_of_subset <|
    (Set.image_mono (support_comp_subset (map_zero f) φ)).trans subset_closure⟩

include hfσ in
/-- A `Γ`-equivariant map of coefficients maps `LP_c(ℚ_pˣ, X)^Γ` into `LP_c(ℚ_pˣ, X')^Γ`. -/
theorem comp_mem_compactKirillovFunctions {φ : ℚ_[p]ˣ → X}
    (hφ : φ ∈ σ.compactKirillovFunctions) : f ∘ φ ∈ σ'.compactKirillovFunctions :=
  ⟨fun a x ↦ by simp [hφ.1 a x, hfσ], hφ.2.comp_left (map_zero f)⟩

variable (h' : ∀ (a : ℤ_[p]ˣ) (y : ℚ_[p]) (v : X'),
    σ' a (τ' (ofAdd y) v) = τ' (ofAdd (((a : ℤ_[p]) : ℚ_[p]) * y)) (σ' a v))
  (hfτ : ∀ (y : ℚ_[p]) (v : X), f (τ (ofAdd y) v) = τ' (ofAdd y) (f v))

/-- **The `P`-equivariant map `LP(ℚ_pˣ, X)^Γ → LP(ℚ_pˣ, X')^Γ`** induced by a map of coefficients
commuting with the actions of `Γ` and of `ℚ_p`. -/
def kirillovMap :
    IntertwiningMap (σ.kirillovSubrep h).toRepresentation
      (σ'.kirillovSubrep h').toRepresentation where
  toFun φ := ⟨f ∘ φ, comp_mem_kirillovFunctions σ hfσ φ.property⟩
  map_add' φ ψ := Subtype.ext <| funext fun x ↦ map_add f _ _
  map_smul' c φ := Subtype.ext <| funext fun x ↦ map_smul f c _
  isIntertwining' g := by
    ext φ x
    simp [hfτ]

@[simp]
theorem coe_kirillovMap_apply (φ : (σ.kirillovSubrep h).toSubmodule) :
    ((kirillovMap σ h hfσ h' hfτ φ : (σ'.kirillovSubrep h').toSubmodule) : ℚ_[p]ˣ → X') =
      f ∘ (φ : ℚ_[p]ˣ → X) :=
  (rfl)

/-- **The `P`-equivariant map `LP_c(ℚ_pˣ, X)^Γ → LP_c(ℚ_pˣ, X')^Γ`** induced by a map of
coefficients commuting with the actions of `Γ` and of `ℚ_p`. -/
def compactKirillovMap :
    IntertwiningMap (σ.compactKirillovSubrep h).toRepresentation
      (σ'.compactKirillovSubrep h').toRepresentation where
  toFun φ := ⟨f ∘ φ, comp_mem_compactKirillovFunctions σ hfσ φ.property⟩
  map_add' φ ψ := Subtype.ext <| funext fun x ↦ map_add f _ _
  map_smul' c φ := Subtype.ext <| funext fun x ↦ map_smul f c _
  isIntertwining' g := by
    ext φ x
    simp [hfτ]

@[simp]
theorem coe_compactKirillovMap_apply (φ : (σ.compactKirillovSubrep h).toSubmodule) :
    ((compactKirillovMap σ h hfσ h' hfτ φ : (σ'.compactKirillovSubrep h').toSubmodule) :
      ℚ_[p]ˣ → X') = f ∘ (φ : ℚ_[p]ˣ → X) :=
  (rfl)

end Action

end Representation

/-! ### The coefficient action `ε(y) e^{t y}` -/

namespace Algebra

variable {F K X : Type*} [CommSemiring F] [CommRing K] [Algebra F K] [AddCommGroup X]
  [Module K X] {t : K}

/-- A power of `t` killing `v` also kills `v` after multiplying `t` by a scalar `y`. -/
theorem lsmul_smul_pow_apply_eq_zero {v : X} {k : ℕ} (hk : t ^ k • v = 0) (y : F) :
    (lsmul K K X (y • t) ^ k) v = 0 := by
  simp only [← map_pow, lsmul_coe]
  rw [smul_pow, smul_def, mul_smul, hk, smul_zero]

/-- Each multiple `y t`, `y ∈ F`, of a locally nilpotent `t` is locally nilpotent. -/
theorem exists_pow_lsmul_smul_apply_eq_zero (ht : ∀ v : X, ∃ n, t ^ n • v = 0) (y : F) (v : X) :
    ∃ n, (lsmul K K X (y • t) ^ n) v = 0 :=
  (ht v).imp fun _ hn ↦ lsmul_smul_pow_apply_eq_zero hn y

end Algebra

namespace AddChar

open Algebra (exists_pow_lsmul_smul_apply_eq_zero lsmul_smul_pow_apply_eq_zero)

variable {F K X : Type*} [CommSemiring F] [CommRing K] [Algebra F K] [AddCommGroup X]
  [Module K X] [Module ℚ X] {t : K} (ht : ∀ v : X, ∃ n, t ^ n • v = 0)

include ht in
/-- `e^{(y + z) t} = e^{y t} e^{z t}`. -/
private theorem locallyNilpotentExp_lsmul_add_smul (y z : F) (v : X) :
    Module.End.locallyNilpotentExp _ (exists_pow_lsmul_smul_apply_eq_zero ht (y + z)) v =
      Module.End.locallyNilpotentExp _ (exists_pow_lsmul_smul_apply_eq_zero ht y)
        (Module.End.locallyNilpotentExp _ (exists_pow_lsmul_smul_apply_eq_zero ht z) v) := by
  have hc : Commute (Algebra.lsmul K K X (y • t)) (Algebra.lsmul K K X (z • t)) :=
    (Commute.all _ _).map _
  have hyz : Algebra.lsmul K K X ((y + z) • t) =
      Algebra.lsmul K K X (y • t) + Algebra.lsmul K K X (z • t) := by
    rw [add_smul, map_add]
  rw [Module.End.locallyNilpotentExp_congr _ _
    (hyz ▸ exists_pow_lsmul_smul_apply_eq_zero ht (y + z)) hyz]
  exact Module.End.locallyNilpotentExp_add_of_commute _ _ hc _ v

variable (ε : AddChar F K) (t) in
/-- **The coefficient action `y ↦ ε(y) e^{t y}`.** For an additive character `ε` of `F` with
values in an `F`-algebra `K` and an element `t ∈ K` acting locally nilpotently on the `K`-module
`X`, the element `y ∈ F` acts by `ε(y) e^{t y}`, where the exponential series is a finite sum at
each vector (`AddChar.kirillovTwist_apply_eq_sum`). The Kirillov model uses `F = ℚ_p`. -/
def kirillovTwist : Representation K (Multiplicative F) X where
  toFun y := ε y.toAdd • (Module.End.locallyNilpotentExp _
    (exists_pow_lsmul_smul_apply_eq_zero ht y.toAdd)).toLinearMap
  map_one' := by
    ext v
    simp
  map_mul' y z := by
    ext v
    simp only [toAdd_mul, AddChar.map_add_eq_mul, LinearMap.smul_apply,
      _root_.mul_apply_eq_comp, LinearEquiv.coe_toLinearMap, map_smul, mul_smul,
      locallyNilpotentExp_lsmul_add_smul ht]
    exact smul_comm _ _ _

variable (ε : AddChar F K)

/-- The action of `y` is `ε(y)` times the exponential of `y t`. -/
theorem kirillovTwist_apply (y : F) (v : X) :
    ε.kirillovTwist t ht (ofAdd y) v =
      ε y • Module.End.locallyNilpotentExp _ (exists_pow_lsmul_smul_apply_eq_zero ht y) v :=
  (rfl)

/-- **`ε(y) e^{t y}` as a truncated series.** At a vector `v` killed by `t ^ k`,
`ε(y) e^{t y} v = ε(y) ∑_{i < k} (y t)^i v / i!`. -/
theorem kirillovTwist_apply_eq_sum {v : X} {k : ℕ} (hk : t ^ k • v = 0) (y : F) :
    ε.kirillovTwist t ht (ofAdd y) v =
      ε y • ∑ i ∈ Finset.range k, (i.factorial : ℚ)⁻¹ • ((y • t) ^ i • v) := by
  rw [kirillovTwist_apply, Module.End.locallyNilpotentExp_apply_eq_sum _ _
    (lsmul_smul_pow_apply_eq_zero hk y)]
  simp only [← map_pow, Algebra.lsmul_coe]

/-- **Naturality.** A `K`-linear map intertwines the actions `ε(y) e^{t y}` on its source and
target. -/
theorem map_kirillovTwist_apply {X' : Type*} [AddCommGroup X'] [Module K X'] [Module ℚ X']
    (ht' : ∀ v : X', ∃ n, t ^ n • v = 0) (f : X →ₗ[K] X') (y : F) (v : X) :
    f (ε.kirillovTwist t ht (ofAdd y) v) = ε.kirillovTwist t ht' (ofAdd y) (f v) := by
  rw [kirillovTwist_apply, kirillovTwist_apply, map_smul,
    Module.End.map_locallyNilpotentExp _ _ (exists_pow_lsmul_smul_apply_eq_zero ht' y) f
      (fun w ↦ by simp only [Algebra.lsmul_coe, map_smul]) v]

/-- **Compatibility with `Γ`.** Let `σ` act on `X` so that `σ_a (y t v) = (a y) t σ_a v` and
`σ_a (ε(y) v) = ε(a y) σ_a v`, as for a semilinear action of `ℤ_pˣ` through the cyclotomic
character. Then `σ_a ε(y) e^{t y} = ε(a y) e^{t a y} σ_a`, the compatibility under which the
Kirillov action preserves `LP(ℚ_pˣ, X)^Γ` and `LP_c(ℚ_pˣ, X)^Γ`. -/
theorem apply_kirillovTwist_apply {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] K]
    (ε : AddChar ℚ_[p] K) {L : Type*} [CommSemiring L] [Module L X]
    (σ : Representation L ℤ_[p]ˣ X)
    (hσt : ∀ (a : ℤ_[p]ˣ) (y : ℚ_[p]) (v : X),
      σ a ((y • t) • v) = ((((a : ℤ_[p]) : ℚ_[p]) * y) • t) • σ a v)
    (hσε : ∀ (a : ℤ_[p]ˣ) (y : ℚ_[p]) (v : X),
      σ a (ε y • v) = ε (((a : ℤ_[p]) : ℚ_[p]) * y) • σ a v)
    (a : ℤ_[p]ˣ) (y : ℚ_[p]) (v : X) :
    σ a (ε.kirillovTwist t ht (ofAdd y) v) =
      ε.kirillovTwist t ht (ofAdd (((a : ℤ_[p]) : ℚ_[p]) * y)) (σ a v) := by
  rw [kirillovTwist_apply, kirillovTwist_apply, hσε,
    Module.End.map_locallyNilpotentExp _ _ (exists_pow_lsmul_smul_apply_eq_zero ht _) (σ a)
      (fun w ↦ by simpa only [Algebra.lsmul_coe] using hσt a y w) v]

end AddChar
