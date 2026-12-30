/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.DifferentialOperator
public import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.Localization.Defs

/-!
# Differential operators on localized modules

Let `A` be a commutative `R`-algebra, `S` a submonoid of `A`, `B` a localization of `A` at `S`,
and `fM : M →ₗ[A] M_S` a localization at `S` of an `A`-module `M`. For a `B`-module `N`, every
differential operator `D : M → N` of order at most `m` over `A` extends in exactly one way along
`fM` to a differential operator `M_S → N` of order at most `m` over `B`. There is no hypothesis on
the characteristic or on finiteness.

Uniqueness is proved by induction on the order: the commutator of an operator on `M_S` with
`s ∈ S` has lower order, and `s` acts invertibly on `N`. For the existence, the commutators
`[D, a]` have extensions `C a` by induction, and the extension `E` of `D` is forced by
`s • E y = E (s • y) - C s y = D x - C s y` whenever `s • y = fM x`.

This is the algebraic input to the comparison of the sheaf of differential operators of a scheme
with the operators of the rings of sections over affine opens, and to the localization of the
modules of principal parts.

## Main definitions

* `TauCeti.differentialOperators.extendOfIsLocalization`: the extension along `fM` of an operator
  of order at most `m` over `A` to an operator of order at most `m` over `B`.
* `TauCeti.differentialOperators.extendOfIsLocalizationEquiv`: extension is an `R`-linear
  equivalence; its inverse is precomposition with `fM`,
  `TauCeti.differentialOperators.restrictOfAlgebra`.

## Main results

* `TauCeti.differentialOperators.eq_of_isLocalizedModule`: two differential operators of finite
  order over `B` on `M_S` are equal once they agree on the image of `M`.
* `TauCeti.differentialOperators.extendOfIsLocalization_apply` and
  `TauCeti.differentialOperators.eq_extendOfIsLocalization`: the extension restricts to `D`, and
  it is the only operator of order at most `m` that does.
* `TauCeti.differentialOperators.extendOfIsLocalization_apply_eq_lift`: in order `0` the extension
  is `IsLocalizedModule.lift`.
* `TauCeti.differentialOperators.coe_extendOfIsLocalization_derivation`: for a derivation the
  extension is `Derivation.extendOfIsLocalization`.
* `TauCeti.differentialOperators.extendOfIsLocalization_id`: when `B = A`, the extension along the
  identity is the identity.
* `TauCeti.differentialOperators.extendOfIsLocalization_derivative_invSelf`: on `R[X]` localized
  at the powers of `X`, the extension of the derivative sends `X⁻¹` to `-X⁻²`.

## Implementation notes

The construction and proofs are adapted from the Tau Ceti pull request #43231 (closed without
being merged), by another contributor.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Quatrième partie, §16.8.
-/

public section

noncomputable section

namespace TauCeti

namespace differentialOperators

/-! ### Uniqueness on localized modules -/

section Uniqueness

variable {R A B M M_S N : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
  [Algebra A B] [Algebra R B]
  [AddCommMonoid M] [Module A M]
  [AddCommMonoid M_S] [Module R M_S] [Module A M_S] [Module B M_S]
  [IsScalarTower A B M_S] [IsScalarTower R B M_S]
  [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]

/-- Two differential operators of finite order over a localization `B` of `A`, from a localized
module `M_S` of `M` to a `B`-module `N`, are equal once they agree on the image of `M`. -/
theorem eq_of_isLocalizedModule (S : Submonoid A) [IsLocalization S B]
    (fM : M →ₗ[A] M_S) [IsLocalizedModule S fM] {m : ℕ} {E₁ E₂ : M_S →ₗ[R] N}
    (hE₁ : E₁ ∈ TauCeti.differentialOperators R B M_S N m)
    (hE₂ : E₂ ∈ TauCeti.differentialOperators R B M_S N m)
    (hf : ∀ x : M, E₁ (fM x) = E₂ (fM x)) : E₁ = E₂ := by
  induction m generalizing E₁ E₂ with
  | zero =>
    ext y
    obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj S fM y
    apply (IsLocalization.map_units B s).smul_left_cancel.mp
    rw [← TauCeti.mem_differentialOperators_zero_iff.1 hE₁,
      ← TauCeti.mem_differentialOperators_zero_iff.1 hE₂, algebraMap_smul, ← Submonoid.smul_def,
      hs, hf]
  | succ m ih =>
    ext y
    obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj S fM y
    -- The commutators with `s` agree on the image of `M`, hence everywhere by induction.
    have hC : TauCeti.smulCommutator R (algebraMap A B s) E₁ =
        TauCeti.smulCommutator R (algebraMap A B s) E₂ := by
      refine ih (TauCeti.smulCommutator_mem_differentialOperators hE₁ _)
        (TauCeti.smulCommutator_mem_differentialOperators hE₂ _) fun x' ↦ ?_
      simp only [TauCeti.smulCommutator_apply_apply, algebraMap_smul, ← map_smul, hf]
    have hy := congr($hC y)
    rw [TauCeti.smulCommutator_apply_apply, TauCeti.smulCommutator_apply_apply, algebraMap_smul,
      ← Submonoid.smul_def, hs, hf, sub_right_inj] at hy
    exact (IsLocalization.map_units B s).smul_left_cancel.mp hy

end Uniqueness

/-! ### Extension to localized modules -/

section Extend

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  {M M_S N : Type*} [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommMonoid M_S] [Module R M_S] [Module A M_S]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
  (S : Submonoid A) (B : Type*) [CommSemiring B] [Algebra A B] [Algebra R B] [IsLocalization S B]
  [Module B M_S] [IsScalarTower A B M_S] [IsScalarTower R B M_S]
  [Module B N] [IsScalarTower A B N] [IsScalarTower R B N]
  (fM : M →ₗ[A] M_S) [IsLocalizedModule S fM]

/-! The extension of an operator `D` of order at most `m + 1` is built from extensions `C a` of
its commutators `smulCommutator R a D`. The hypotheses `hC_mem` and `hC_f` of the following
private lemmas say that `C a` has order at most `m` over `B` and restricts to
`smulCommutator R a D` on the image of `M`. -/

variable {m : ℕ} {D : M →ₗ[R] N} {C : A → M_S →ₗ[R] N}

variable {B fM}

include S

/-- The extended commutators satisfy the cocycle rule of commutators,
`C (a₁ * a₂) y = a₁ • C a₂ y + C a₁ (a₂ • y)`. -/
private theorem commutator_mul_eq
    (hC_mem : ∀ a : A, C a ∈ differentialOperators R B M_S N m)
    (hC_f : ∀ (a : A) (x : M), C a (fM x) = smulCommutator R a D x) (a₁ a₂ : A) (y : M_S) :
    C (a₁ * a₂) y = algebraMap A B a₁ • C a₂ y + C a₁ (algebraMap A B a₂ • y) := by
  have hR : algebraMap A B a₁ • C a₂ +
      C a₁ ∘ₗ (LinearMap.lsmul B M_S (algebraMap A B a₂)).restrictScalars R ∈
        differentialOperators R B M_S N m :=
    add_mem (smul_mem_differentialOperators _ (hC_mem a₂))
      (comp_restrictScalars_mem_differentialOperators (hC_mem a₁) _)
  refine congr($(eq_of_isLocalizedModule S fM (hC_mem _) hR
    fun x ↦ ?_) y)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.coe_restrictScalars, LinearMap.lsmul_apply, algebraMap_smul, ← map_smul, hC_f,
    smulCommutator_apply_apply, smul_sub, smul_smul]
  abel

/-- If `s • y = fM x`, then multiplying `D x - C s y` by `a : A` gives `D (a • x) - C (a * s) y`. -/
private theorem algebraMap_smul_sub_commutator
    (hC_mem : ∀ a : A, C a ∈ differentialOperators R B M_S N m)
    (hC_f : ∀ (a : A) (x : M), C a (fM x) = smulCommutator R a D x)
    {y : M_S} {x : M} {s : A} (hs : s • y = fM x) (a : A) :
    algebraMap A B a • (D x - C s y) = D (a • x) - C (a * s) y := by
  have h : D (a • x) = algebraMap A B a • D x + C a (algebraMap A B s • y) := by
    rw [algebraMap_smul B s y, hs, hC_f, smulCommutator_apply_apply, algebraMap_smul B a (D x)]
    abel
  rw [h, commutator_mul_eq S hC_mem hC_f a s y, smul_sub]
  abel

/-- The element `s⁻¹ • (D x - C s y)` of `N` does not depend on the presentation
`s • y = fM x`. -/
private theorem mk'_one_smul_sub_commutator_eq
    (hC_mem : ∀ a : A, C a ∈ differentialOperators R B M_S N m)
    (hC_f : ∀ (a : A) (x : M), C a (fM x) = smulCommutator R a D x)
    {y : M_S} {x₁ x₂ : M} {s₁ s₂ : S} (hs₁ : s₁ • y = fM x₁) (hs₂ : s₂ • y = fM x₂) :
    IsLocalization.mk' B (1 : A) s₁ • (D x₁ - C s₁ y) =
      IsLocalization.mk' B (1 : A) s₂ • (D x₂ - C s₂ y) := by
  rw [Submonoid.smul_def] at hs₁ hs₂
  have hfeq : fM ((s₂ : A) • x₁) = fM ((s₁ : A) • x₂) := by
    rw [map_smul, map_smul, ← hs₁, ← hs₂, smul_comm]
  obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := S) hfeq
  rw [Submonoid.smul_def, Submonoid.smul_def] at ht
  -- Cross-multiplied, both sides become `D (t • s₂ • x₁) - C (t * (s₂ * s₁)) y` after
  -- multiplication by `t`, whose image in `B` is a unit.
  have hcross :
      algebraMap A B s₂ • (D x₁ - C s₁ y) = algebraMap A B s₁ • (D x₂ - C s₂ y) := by
    apply (IsLocalization.map_units B t).smul_left_cancel.mp
    have hs₁₂ : ((s₂ : A) * s₁) • y = fM ((s₂ : A) • x₁) := by rw [mul_smul, hs₁, map_smul]
    have hs₂₁ : ((s₁ : A) * s₂) • y = fM ((s₁ : A) • x₂) := by rw [mul_smul, hs₂, map_smul]
    rw [algebraMap_smul_sub_commutator S hC_mem hC_f hs₁ s₂,
      algebraMap_smul_sub_commutator S hC_mem hC_f hs₂ s₁,
      algebraMap_smul_sub_commutator S hC_mem hC_f hs₁₂ t,
      algebraMap_smul_sub_commutator S hC_mem hC_f hs₂₁ t, ht, mul_comm (s₂ : A) s₁]
  apply (IsLocalization.map_units B s₁).smul_left_cancel.mp
  apply (IsLocalization.map_units B s₂).smul_left_cancel.mp
  rw [IsLocalization.algebraMap_smul_mk'_one_smul B,
    smul_comm (algebraMap A B s₂) (algebraMap A B s₁),
    IsLocalization.algebraMap_smul_mk'_one_smul B]
  exact hcross

variable (B fM) in
/-- The value at `y` of the extension of `D`: `s⁻¹ • (D x - C s y)` for a chosen presentation
`s • y = fM x`. -/
private def extendSuccFun (D : M →ₗ[R] N) (C : A → M_S →ₗ[R] N) (y : M_S) : N :=
  let p := (IsLocalizedModule.surj S fM y).choose
  IsLocalization.mk' B (1 : A) p.2 • (D p.1 - C p.2 y)

private theorem algebraMap_smul_extendSuccFun
    (hC_mem : ∀ a : A, C a ∈ differentialOperators R B M_S N m)
    (hC_f : ∀ (a : A) (x : M), C a (fM x) = smulCommutator R a D x)
    {y : M_S} {x : M} {s : S} (hs : s • y = fM x) :
    algebraMap A B s • extendSuccFun S B fM D C y = D x - C s y := by
  rw [extendSuccFun, mk'_one_smul_sub_commutator_eq S hC_mem hC_f
    (IsLocalizedModule.surj S fM y).choose_spec hs, IsLocalization.algebraMap_smul_mk'_one_smul B]

variable (B fM) in
/-- The extension of an operator of order at most `0`: the `B`-linear map induced by
`IsLocalizedModule.lift`. -/
private def extendZero (D : differentialOperators R A M N 0) :
    differentialOperators R B M_S N 0 :=
  letI := isLocalizedModule_id S N B
  (differentialOperatorsZeroEquiv R B M_S N).symm
    ((IsLocalizedModule.lift S fM (differentialOperatorsZeroEquiv R A M N D)
      (IsLocalizedModule.map_units (LinearMap.id : N →ₗ[A] N))).extendScalarsOfIsLocalization S B)

private theorem extendZero_apply (D : differentialOperators R A M N 0) (x : M) :
    (extendZero S B fM D : M_S →ₗ[R] N) (fM x) = (D : M →ₗ[R] N) x := by
  simp [extendZero]

variable [IsScalarTower R A B]

variable (D C) in
/-- The extension of `D`, as an `R`-linear map. -/
private def extendSucc (hC_mem : ∀ a : A, C a ∈ differentialOperators R B M_S N m)
    (hC_f : ∀ (a : A) (x : M), C a (fM x) = smulCommutator R a D x) : M_S →ₗ[R] N where
  toFun := extendSuccFun S B fM D C
  map_add' y₁ y₂ := by
    obtain ⟨⟨x₁, s₁⟩, hs₁⟩ := IsLocalizedModule.surj S fM y₁
    obtain ⟨⟨x₂, s₂⟩, hs₂⟩ := IsLocalizedModule.surj S fM y₂
    have h₁ : (s₁ * s₂) • y₁ = fM ((s₂ : A) • x₁) := by
      rw [mul_comm, mul_smul, hs₁, Submonoid.smul_def, map_smul]
    have h₂ : (s₁ * s₂) • y₂ = fM ((s₁ : A) • x₂) := by
      rw [mul_smul, hs₂, Submonoid.smul_def, map_smul]
    have h₁₂ : (s₁ * s₂) • (y₁ + y₂) = fM ((s₂ : A) • x₁ + (s₁ : A) • x₂) := by
      rw [smul_add, h₁, h₂, map_add]
    apply (IsLocalization.map_units B (s₁ * s₂)).smul_left_cancel.mp
    rw [smul_add, algebraMap_smul_extendSuccFun S hC_mem hC_f h₁₂,
      algebraMap_smul_extendSuccFun S hC_mem hC_f h₁,
      algebraMap_smul_extendSuccFun S hC_mem hC_f h₂, map_add, map_add]
    abel
  map_smul' r y := by
    have := IsScalarTower.to₁₂₄ R A B M_S
    obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj S fM y
    have hrs : s • (r • y) = fM (r • x) := by
      rw [smul_comm, hs, LinearMap.map_smul_of_tower]
    apply (IsLocalization.map_units B s).smul_left_cancel.mp
    rw [RingHom.id_apply, algebraMap_smul_extendSuccFun S hC_mem hC_f hrs, smul_comm _ r,
      algebraMap_smul_extendSuccFun S hC_mem hC_f hs, map_smul, map_smul, smul_sub]

private theorem extendSucc_apply
    (hC_mem : ∀ a : A, C a ∈ differentialOperators R B M_S N m)
    (hC_f : ∀ (a : A) (x : M), C a (fM x) = smulCommutator R a D x) (y : M_S) :
    extendSucc S D C hC_mem hC_f y = extendSuccFun S B fM D C y :=
  rfl

private theorem extendSucc_apply_apply
    (hC_mem : ∀ a : A, C a ∈ differentialOperators R B M_S N m)
    (hC_f : ∀ (a : A) (x : M), C a (fM x) = smulCommutator R a D x) (x : M) :
    extendSucc S D C hC_mem hC_f (fM x) = D x := by
  have h := algebraMap_smul_extendSuccFun S hC_mem hC_f (one_smul S (fM x))
  rw [OneMemClass.coe_one, map_one, one_smul, hC_f] at h
  simpa [extendSucc_apply] using h

/-- The commutator of the extension with `a : A` is the extension `C a` of `[D, a]`. -/
private theorem smulCommutator_algebraMap_extendSucc
    (hC_mem : ∀ a : A, C a ∈ differentialOperators R B M_S N m)
    (hC_f : ∀ (a : A) (x : M), C a (fM x) = smulCommutator R a D x) (a : A) :
    smulCommutator R (algebraMap A B a) (extendSucc S D C hC_mem hC_f) = C a := by
  ext y
  obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj S fM y
  have hs' : (s : A) • y = fM x := by rwa [Submonoid.smul_def] at hs
  have hay : s • (algebraMap A B a • y) = fM (a • x) := by
    rw [algebraMap_smul, smul_comm, hs, map_smul]
  apply (IsLocalization.map_units B s).smul_left_cancel.mp
  rw [smulCommutator_apply_apply, smul_sub, extendSucc_apply, extendSucc_apply,
    algebraMap_smul_extendSuccFun S hC_mem hC_f hay,
    smul_comm (algebraMap A B s) (algebraMap A B a), algebraMap_smul_extendSuccFun S hC_mem hC_f hs,
    algebraMap_smul_sub_commutator S hC_mem hC_f hs' a, mul_comm a (s : A),
    commutator_mul_eq S hC_mem hC_f s a y]
  abel

private theorem extendSucc_mem_differentialOperators
    (hC_mem : ∀ a : A, C a ∈ differentialOperators R B M_S N m)
    (hC_f : ∀ (a : A) (x : M), C a (fM x) = smulCommutator R a D x) :
    extendSucc S D C hC_mem hC_f ∈ differentialOperators R B M_S N (m + 1) := by
  refine mem_differentialOperators_succ_iff.2 fun b ↦ ?_
  set E := extendSucc S D C hC_mem hC_f
  obtain ⟨⟨a, t⟩, ht⟩ := IsLocalization.surj S b
  -- From `b * t = a`: `C a = t • [E, b] + b • C t + [[E, b], t]`, so `t • [E, b]` has order
  -- at most `m`, and `t` is a unit of `B`.
  have hmul : C a = algebraMap A B t • smulCommutator R b E + b • C t +
      smulCommutator R b (C t) := by
    rw [← smulCommutator_algebraMap_extendSucc S hC_mem hC_f a, ← ht, mul_comm b,
      smulCommutator_mul, smulCommutator_algebraMap_extendSucc S hC_mem hC_f t]
  have hsub : algebraMap A B t • smulCommutator R b E ∈ differentialOperators R B M_S N m := by
    have h : algebraMap A B t • smulCommutator R b E =
        C a + -smulCommutator R b (C t) + -(b • C t) := by
      rw [hmul]
      abel
    rw [h]
    exact add_mem (add_mem (hC_mem a) (neg_mem_differentialOperators
      (smulCommutator_mem_differentialOperators (differentialOperators_le_succ m (hC_mem t)) b)))
      (neg_mem_differentialOperators (smul_mem_differentialOperators b (hC_mem t)))
  have h := smul_mem_differentialOperators (IsLocalization.mk' B (1 : A) t) hsub
  rwa [IsLocalization.mk'_one_smul_algebraMap_smul B] at h

variable (B fM) in
/-- The extension of an operator of order at most `m`, together with its restriction property.
In order `0` it is `IsLocalizedModule.lift`; in order `m + 1` it is `extendSucc`, built from the
extensions of the commutators. -/
private def extendAux :
    ∀ {m : ℕ} (D : differentialOperators R A M N m),
      { E : differentialOperators R B M_S N m //
        ∀ x : M, (E : M_S →ₗ[R] N) (fM x) = (D : M →ₗ[R] N) x }
  | 0, D => ⟨extendZero S B fM D, extendZero_apply S D⟩
  | _ + 1, D =>
    let c a := extendAux
      ⟨smulCommutator R a D.val, smulCommutator_mem_differentialOperators D.property a⟩
    have hc_mem a := (c a).val.property
    have hc_f a := (c a).property
    ⟨⟨extendSucc S D.val (fun a ↦ (c a).val.val) hc_mem hc_f,
      extendSucc_mem_differentialOperators S hc_mem hc_f⟩, extendSucc_apply_apply S hc_mem hc_f⟩

variable (B fM) in
/-- **Extension of a differential operator to a localization.** For a localization `B` of `A` at
`S`, a localization `fM : M →ₗ[A] M_S` of `M` at `S` and a `B`-module `N`, an operator
`D : M → N` of order at most `m` over `A` extends along `fM` to an operator `M_S → N` of order at
most `m` over `B` (`extendOfIsLocalization_apply`), and this extension is unique
(`eq_extendOfIsLocalization`). -/
def extendOfIsLocalization (D : differentialOperators R A M N m) :
    differentialOperators R B M_S N m :=
  (extendAux S B fM D).val

/-- The extension of `D` restricts to `D` along `fM`. -/
@[simp]
theorem extendOfIsLocalization_apply (D : differentialOperators R A M N m) (x : M) :
    (extendOfIsLocalization S B fM D : M_S →ₗ[R] N) (fM x) = (D : M →ₗ[R] N) x :=
  (extendAux S B fM D).property x

/-- An operator of order at most `m` over `B` that restricts to `D` along `fM` is the extension
of `D`. -/
theorem eq_extendOfIsLocalization {D : differentialOperators R A M N m}
    {E : differentialOperators R B M_S N m}
    (hE : ∀ x : M, (E : M_S →ₗ[R] N) (fM x) = (D : M →ₗ[R] N) x) :
    E = extendOfIsLocalization S B fM D :=
  Subtype.ext <| eq_of_isLocalizedModule S fM E.property
    (extendOfIsLocalization S B fM D).property fun x ↦ by simp [hE]

/-- Extension along `fM` turns multiplication by `a : A` into multiplication by its image in
`B`. -/
@[simp]
theorem extendOfIsLocalization_smul (a : A) (D : differentialOperators R A M N m) :
    extendOfIsLocalization S B fM (a • D) = algebraMap A B a • extendOfIsLocalization S B fM D :=
  (eq_extendOfIsLocalization S fun x ↦ by simp [algebraMap_smul]).symm

/-- Extension along `fM` commutes with multiplication by scalars in `R`. -/
@[simp]
theorem extendOfIsLocalization_smul_of_tower (r : R) (D : differentialOperators R A M N m) :
    extendOfIsLocalization S B fM (r • D) = r • extendOfIsLocalization S B fM D :=
  (eq_extendOfIsLocalization S fun x ↦ by simp).symm

/-- The extension of the zero operator is zero. -/
@[simp]
theorem extendOfIsLocalization_zero :
    extendOfIsLocalization S B fM (0 : differentialOperators R A M N m) = 0 :=
  (eq_extendOfIsLocalization S fun _ ↦ by simp).symm

/-- Extension along `fM` is additive. -/
@[simp]
theorem extendOfIsLocalization_add (D₁ D₂ : differentialOperators R A M N m) :
    extendOfIsLocalization S B fM (D₁ + D₂) =
      extendOfIsLocalization S B fM D₁ + extendOfIsLocalization S B fM D₂ :=
  (eq_extendOfIsLocalization S fun x ↦ by simp).symm

/-- Extension commutes with the inclusions of the operators of order at most `n` into those of
order at most `m`, for `n ≤ m`. -/
theorem inclusion_extendOfIsLocalization {n : ℕ} (h : n ≤ m)
    (D : differentialOperators R A M N n) :
    Submodule.inclusion (differentialOperators_mono h) (extendOfIsLocalization S B fM D) =
      extendOfIsLocalization S B fM (Submodule.inclusion (differentialOperators_mono h) D) :=
  eq_extendOfIsLocalization S fun x ↦ extendOfIsLocalization_apply S D x

/-- In order `0`, the extension of an `A`-linear map is `IsLocalizedModule.lift`. -/
theorem extendOfIsLocalization_apply_eq_lift (D : differentialOperators R A M N 0)
    (h : ∀ s : S, IsUnit (algebraMap A (Module.End A N) s)) (y : M_S) :
    (extendOfIsLocalization S B fM D : M_S →ₗ[R] N) y =
      IsLocalizedModule.lift S fM (differentialOperatorsZeroEquiv R A M N D) h y := by
  rw [← eq_extendOfIsLocalization S (extendZero_apply S D)]
  simp [extendZero]

variable (B fM m) in
/-- Extension along `fM` is an `R`-linear equivalence from the operators of order at most `m` on
`M` over `A` to those on `M_S` over `B`, with inverse the precomposition with `fM`. -/
def extendOfIsLocalizationEquiv :
    differentialOperators R A M N m ≃ₗ[R] differentialOperators R B M_S N m :=
  LinearEquiv.ofLinearMap
    { toFun := extendOfIsLocalization S B fM
      map_add' := extendOfIsLocalization_add S
      map_smul' := extendOfIsLocalization_smul_of_tower S }
    (restrictOfAlgebra B fM m)
    (LinearMap.ext fun _ ↦ (eq_extendOfIsLocalization S fun _ ↦ by simp).symm)
    (LinearMap.ext fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp)

@[simp]
theorem extendOfIsLocalizationEquiv_apply (D : differentialOperators R A M N m) :
    extendOfIsLocalizationEquiv S B fM m D = extendOfIsLocalization S B fM D :=
  (rfl)

@[simp]
theorem extendOfIsLocalizationEquiv_symm_apply (E : differentialOperators R B M_S N m) :
    (extendOfIsLocalizationEquiv S B fM m).symm E = restrictOfAlgebra B fM m E :=
  (rfl)

/-- Restricting the extension of `D` along `fM` gives back `D`. -/
@[simp]
theorem restrictOfAlgebra_extendOfIsLocalization (D : differentialOperators R A M N m) :
    restrictOfAlgebra B fM m (extendOfIsLocalization S B fM D) = D :=
  (extendOfIsLocalizationEquiv S B fM m).symm_apply_apply D

/-- Extending the restriction of `E` along `fM` gives back `E`. -/
@[simp]
theorem extendOfIsLocalization_restrictOfAlgebra (E : differentialOperators R B M_S N m) :
    extendOfIsLocalization S B fM (restrictOfAlgebra B fM m E) = E :=
  (extendOfIsLocalizationEquiv S B fM m).apply_symm_apply E

/-- Extension along `fM` is bijective on differential operators of order at most `m`. -/
theorem extendOfIsLocalization_bijective :
    Function.Bijective
      (extendOfIsLocalization (R := R) (A := A) (M := M) (M_S := M_S) (N := N) (m := m) S B fM) :=
  (extendOfIsLocalizationEquiv S B fM m).bijective

/-- Two differential operators on `M` have the same extension to `M_S` iff they are equal. -/
@[simp]
theorem extendOfIsLocalization_inj {D₁ D₂ : differentialOperators R A M N m} :
    extendOfIsLocalization S B fM D₁ = extendOfIsLocalization S B fM D₂ ↔ D₁ = D₂ :=
  (extendOfIsLocalizationEquiv S B fM m).injective.eq_iff

/-- Two differential operators on `M_S` have the same restriction to `M` iff they are equal. -/
theorem restrictOfAlgebra_inj {E₁ E₂ : differentialOperators R B M_S N m} :
    restrictOfAlgebra B fM m E₁ = restrictOfAlgebra B fM m E₂ ↔ E₁ = E₂ :=
  (extendOfIsLocalizationEquiv S B fM m).symm.injective.eq_iff

end Extend

section ExtendRing

/-! Over a commutative ring `R`, the operators form an additive group, and extension commutes
with negation and subtraction. -/

variable {R A : Type*} [CommRing R] [CommSemiring A] [Algebra R A]
  {M M_S N : Type*} [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommMonoid M_S] [Module R M_S] [Module A M_S]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
  (S : Submonoid A) {B : Type*} [CommSemiring B] [Algebra A B] [Algebra R B] [IsLocalization S B]
  [IsScalarTower R A B]
  [Module B M_S] [IsScalarTower A B M_S] [IsScalarTower R B M_S]
  [Module B N] [IsScalarTower A B N] [IsScalarTower R B N]
  {fM : M →ₗ[A] M_S} [IsLocalizedModule S fM] {m : ℕ}

/-- Extension along `fM` commutes with negation. -/
@[simp]
theorem extendOfIsLocalization_neg (D : differentialOperators R A M N m) :
    extendOfIsLocalization S B fM (-D) = -extendOfIsLocalization S B fM D :=
  (eq_extendOfIsLocalization S fun _ ↦ by simp).symm

/-- Extension along `fM` commutes with subtraction. -/
@[simp]
theorem extendOfIsLocalization_sub (D₁ D₂ : differentialOperators R A M N m) :
    extendOfIsLocalization S B fM (D₁ - D₂) =
      extendOfIsLocalization S B fM D₁ - extendOfIsLocalization S B fM D₂ :=
  (eq_extendOfIsLocalization S fun _ ↦ by simp).symm

end ExtendRing

/-- For `B = A`, when the elements of `S` are units, the extension along the identity is the
identity. -/
theorem extendOfIsLocalization_id {R A M N : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (S : Submonoid A) [IsLocalization S A] [IsLocalizedModule S (LinearMap.id : M →ₗ[A] M)]
    {m : ℕ} (D : differentialOperators R A M N m) :
    extendOfIsLocalization S A LinearMap.id D = D :=
  (eq_extendOfIsLocalization S fun _ ↦ rfl).symm

/-! ### Derivations -/

section Derivation

variable {R A B N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (S : Submonoid A) [CommRing B] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
  [IsLocalization S B]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N] [Module B N]
  [IsScalarTower A B N] [IsScalarTower R B N]

/-- For a derivation, the extension as an operator of order at most `1` is the extension
`Derivation.extendOfIsLocalization` as a derivation. -/
theorem coe_extendOfIsLocalization_derivation (D : Derivation R A N) :
    (extendOfIsLocalization S B (Algebra.linearMap A B)
        ⟨D.toLinearMap, D.mem_differentialOperators_one⟩ : B →ₗ[R] N) =
      (D.extendOfIsLocalization S (T := B)).toLinearMap :=
  eq_of_isLocalizedModule S (Algebra.linearMap A B)
    (extendOfIsLocalization S B (Algebra.linearMap A B)
      ⟨D.toLinearMap, D.mem_differentialOperators_one⟩).property
    (D.extendOfIsLocalization S (T := B)).mem_differentialOperators_one fun a ↦ by
      simpa using extendOfIsLocalization_apply S (B := B) (fM := Algebra.linearMap A B)
        ⟨D.toLinearMap, D.mem_differentialOperators_one⟩ a

end Derivation

open Polynomial in
/-- On a localization `T` of `R[X]` away from `X`, the extension of the derivative sends `X⁻¹` to
`-X⁻²`. -/
theorem extendOfIsLocalization_derivative_invSelf {R T : Type*} [CommRing R] [CommRing T]
    [Algebra R[X] T] [Algebra R T] [IsScalarTower R R[X] T] [IsLocalization.Away (X : R[X]) T] :
    (extendOfIsLocalization (.powers X) T (Algebra.linearMap R[X] T)
        ⟨_, ((Algebra.linearMap R[X] T).compDer
          (derivative' (R := R))).mem_differentialOperators_one⟩ : T →ₗ[R] T)
      (IsLocalization.Away.invSelf (X : R[X])) =
        -IsLocalization.Away.invSelf (S := T) (X : R[X]) ^ 2 := by
  rw [coe_extendOfIsLocalization_derivation]
  set δ := ((Algebra.linearMap R[X] T).compDer (derivative' (R := R))).extendOfIsLocalization
    (.powers X) (T := T)
  set u := IsLocalization.Away.invSelf (S := T) (X : R[X])
  have hX : δ (algebraMap R[X] T X) = 1 := by simp [δ]
  have hu : u * algebraMap R[X] T X = 1 := by
    rw [mul_comm]; exact IsLocalization.Away.mul_invSelf (X : R[X])
  simpa [hX, smul_eq_mul] using δ.leibniz_of_mul_eq_one hu

end differentialOperators

end TauCeti
