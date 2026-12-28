/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.Derivation.DifferentialOperator.PrincipalParts.Symbol.Basic
import TauCeti.LinearAlgebra.SymmetricPower.Algebra
import TauCeti.RingTheory.Derivation.FormallySmooth
import TauCeti.RingTheory.Ideal.AssociatedGraded.SymmetricAlgebra

/-!
# Symbols of differential operators over formally smooth algebras

Let `A` be a formally smooth algebra over a commutative ring `R` and `M` an `A`-module. We show that
the sequence of `A`-modules

`0 → M ⊗[A] Sym^(m+1) Ω[A⁄R] → P^(m+1)(M) → P^m(M) → 0`

is exact, so the kernel on which the symbol of an operator of order at most `m + 1` is defined is
`M ⊗[A] Sym^(m+1) Ω[A⁄R]`. The symbol is then the `A`-linear map
`x ⊗ da₁ ⋯ daₘ₊₁ ↦ [⋯[D, a₁], …, aₘ₊₁] x`. No finiteness is assumed of `A`, and no flatness of `M`.

For `M` projective the modules of principal parts are projective, the sequence splits, and every
`A`-linear map `M ⊗[A] Sym^(m+1) Ω[A⁄R] → N` is the symbol of a differential operator.

## Main definitions

* `TauCeti.PrincipalParts.kerTransitionEquiv`: the `A`-linear equivalence between
  `M ⊗[A] Sym^(m+1) Ω[A⁄R]` and the kernel of `P^(m+1)(M) → P^m(M)`.

## Main results

* `TauCeti.PrincipalParts.ofSymmetricPower_injective`: exactness on the left.
* `TauCeti.PrincipalParts.symbol_kerTransitionEquiv_tmul_tprod_D`: the values of the symbol.
* `TauCeti.PrincipalParts.instProjective`: principal parts of a projective module are projective.
* `TauCeti.PrincipalParts.symbol_surjective`,
  `TauCeti.PrincipalParts.exists_lift_comp_ofSymmetricPower_eq`: for `M` projective, every possible
  symbol is attained.

## Implementation notes

The usual proof of injectivity uses that the diagonal ideal of a smooth algebra is locally generated
by a regular sequence. Instead we construct a retraction of `ofSymmetricPower` directly. Let `I` be
the irrelevant ideal of `Sym Ω[A⁄R]`. By formal smoothness, the algebra map `a ↦ a - da` into
`Sym Ω[A⁄R] / I²` lifts to an algebra map `θ` into `Sym Ω[A⁄R] / I^(m+1)`. The map `a ⊗ x ↦ θ a ⊗ x`
turns the diagonal difference of `a` into multiplication by `a - θ a`, which has leading term `da`.
So it vanishes on the relations of order `m`, and its component of degree `m` sends the image of
`x ⊗ da₁ ⋯ daₘ` in `P^m(M)` back to `x ⊗ da₁ ⋯ daₘ`.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Quatrième partie, §§16.7–16.8 and 16.10.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.PrincipalParts

section Deform

variable {R A M Q : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [CommRing Q] [Algebra R Q] [Algebra A Q] [IsScalarTower R A Q] (θ : A →ₐ[R] Q)

variable (M) in
/-- The map `a ⊗ x ↦ θ a ⊗ x` from `A ⊗[R] M` to `Q ⊗[A] M`, for an `R`-algebra map `θ : A → Q`
into an `A`-algebra that need not be `A`-linear. -/
private def deform : A ⊗[R] M →ₗ[R] Q ⊗[A] M :=
  TensorProduct.mapOfCompatibleSMul A R R Q M ∘ₗ θ.toLinearMap.rTensor M

private theorem deform_tmul (a : A) (x : M) : deform M θ (a ⊗ₜ x) = θ a ⊗ₜ x := by
  simp [deform]

private theorem deform_smul (a : A) (z : A ⊗[R] M) :
    deform M θ (a • z) = θ a • deform M θ z := by
  induction z using TensorProduct.inductionOn with
  | tmul b x => simp [deform_tmul, TensorProduct.smul_tmul']
  | add y z hy hz => simp only [smul_add, map_add, hy, hz]

/-- `deform` turns the diagonal difference of `a` into multiplication by `a - θ a`. -/
private theorem deform_diagDiff (a : A) (z : A ⊗[R] M) :
    deform M θ (diagDiff R a z) = (algebraMap A Q a - θ a) • deform M θ z := by
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    simp [deform_tmul, TensorProduct.smul_tmul', sub_mul, TensorProduct.sub_tmul, Algebra.smul_def]
  | add y z hy hz => simp only [smul_add, map_add, hy, hz]

private theorem deform_list_prod_diagDiff {m : ℕ} (a : Fin m → A) (x : M) :
    deform M θ ((List.ofFn fun i ↦ diagDiff R (a i)).prod (1 ⊗ₜ x)) =
      (∏ i, (algebraMap A Q (a i) - θ (a i))) ⊗ₜ x := by
  induction m with
  | zero => simp [deform_tmul]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, deform_diagDiff, ih,
      Fin.prod_univ_succ, TensorProduct.smul_tmul', smul_eq_mul]

/-- If the elements `a - θ a` lie in an ideal with vanishing `(m + 1)`-st power, then `deform`
vanishes on the relations of order `m`. -/
private theorem principalPartsRel_le_ker_deform {J : Ideal Q} {m : ℕ} (hJ : J ^ (m + 1) = ⊥)
    (hθ : ∀ a, algebraMap A Q a - θ a ∈ J) :
    (principalPartsRel R A M m).restrictScalars R ≤ LinearMap.ker (deform M θ) := by
  intro z hz
  rw [Submodule.restrictScalars_mem, principalPartsRel_eq_span] at hz
  rw [LinearMap.mem_ker]
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, x, rfl⟩ := hz
    have h : ∏ i, (algebraMap A Q (a i) - θ (a i)) ∈ J ^ (m + 1) := by
      simpa using Ideal.prod_mem_prod (s := .univ) (I := fun _ : Fin (m + 1) ↦ J)
        fun i _ ↦ hθ (a i)
    rw [hJ, Ideal.mem_bot] at h
    rw [deform_list_prod_diagDiff, h, TensorProduct.zero_tmul]
  | zero => exact map_zero _
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul a z _ hz => rw [deform_smul, hz, smul_zero]

end Deform

section FormallySmooth

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

variable (R A) in
/-- The irrelevant ideal of `Sym Ω[A⁄R]`. -/
private abbrev irrelevantIdeal : Ideal (SymmetricAlgebra A Ω[A⁄R]) :=
  (HomogeneousIdeal.irrelevant (SymmetricAlgebra.homogeneousSubmodule A Ω[A⁄R])).toIdeal

variable (R A) in
/-- For `A` formally smooth, the map `a ↦ a - da` modulo decomposable elements lifts to an algebra
map `θ` into the truncated symmetric algebra `Sym Ω[A⁄R] / I ^ (m + 1)`. The elements `a - θ a` then
have leading term `da`, so a product of `m` of them is the product of the differentials. -/
private theorem exists_algHom_prod_sub_eq [Algebra.FormallySmooth R A] (m : ℕ) :
    ∃ θ : A →ₐ[R] SymmetricAlgebra A Ω[A⁄R] ⧸ irrelevantIdeal R A ^ (m + 1),
      (∀ a, algebraMap A _ a - θ a ∈ (irrelevantIdeal R A).map (Ideal.Quotient.mk _)) ∧
      ∀ a : Fin m → A, ∏ i, (algebraMap A _ (a i) - θ (a i)) =
        Ideal.Quotient.mk _ (∏ i, SymmetricAlgebra.ι A _ (KaehlerDifferential.D R A (a i))) := by
  let π := Ideal.Quotient.mkₐ A (irrelevantIdeal R A ^ (m + 1))
  let J := (irrelevantIdeal R A).map (Ideal.Quotient.mk (irrelevantIdeal R A ^ (m + 1)))
  have hJ : J ^ (m + 1) = ⊥ := by rw [← Ideal.map_pow, Ideal.map_quotient_self]
  let δ := (π.toLinearMap ∘ₗ SymmetricAlgebra.ι A Ω[A⁄R]).compDer (KaehlerDifferential.D R A)
  -- By the definitions of `compDer` and `Ideal.Quotient.mkₐ`.
  have hδ (a : A) :
      δ a = Ideal.Quotient.mk _ (SymmetricAlgebra.ι A _ (KaehlerDifferential.D R A a)) := rfl
  have hδJ (a : A) : δ a ∈ J :=
    Ideal.mem_map_of_mem _ <| HomogeneousIdeal.mem_iff.2 <|
      SymmetricAlgebra.mem_irrelevant_iff_algebraMapInv_eq_zero.2 <|
        SymmetricAlgebra.algebraMapInv_ι _
  obtain ⟨θ, hθ⟩ := (-δ).exists_algHom_sub_sub_mem_sq_of_formallySmooth ⟨m + 1, hJ⟩
    fun a ↦ neg_mem (hδJ a)
  have hθδ (a : A) : algebraMap A _ a - θ a - δ a ∈ J ^ 2 := by
    convert neg_mem (hθ a) using 1
    simp only [neg_apply]
    ring
  have hθJ (a : A) : algebraMap A _ a - θ a ∈ J :=
    (Submodule.sub_mem_iff_left _ (hδJ a)).1 (Ideal.pow_le_self two_ne_zero (hθδ a))
  refine ⟨θ, hθJ, fun a ↦ ?_⟩
  have h := Ideal.AssociatedGraded.prod_sub_prod_mem_pow_card_succ .univ
    (x := fun i ↦ ⟨_, hθJ (a i)⟩) (y := fun i ↦ ⟨_, hδJ (a i)⟩) fun i _ ↦ hθδ (a i)
  rw [Finset.card_fin, hJ, Ideal.mem_bot, sub_eq_zero] at h
  simpa only [hδ, map_prod] using h

variable (R A M) in
/-- For `A` formally smooth over `R`, the map `ofSymmetricPower : M ⊗ Symᵐ Ω[A⁄R] → P^m(M)` has an
`R`-linear retraction. For `m = 1` such a retraction exists for every `A`, by
`toTensorKaehler_ofTensorKaehler`. -/
theorem exists_leftInverse_ofSymmetricPower [Algebra.FormallySmooth R A] (m : ℕ) :
    ∃ ρ : PrincipalParts R A M m →ₗ[R] M ⊗[A] Sym[A]^m Ω[A⁄R],
      Function.LeftInverse ρ (ofSymmetricPower R A M m) := by
  obtain ⟨θ, hθJ, hθ⟩ := exists_algHom_prod_sub_eq R A m
  have hle := principalPartsRel_le_ker_deform (M := M) (m := m) θ
    (by rw [← Ideal.map_pow, Ideal.map_quotient_self]) hθJ
  -- The projection to degree `m`, which factors through the truncated symmetric algebra.
  have hker : (irrelevantIdeal R A ^ (m + 1)).restrictScalars A ≤
      LinearMap.ker (SymmetricPower.ofSymmetricAlgebra A Ω[A⁄R] m) := fun s hs ↦
    LinearMap.mem_ker.2 <| SymmetricPower.ofSymmetricAlgebra_eq_zero_of_mem_irrelevant_pow A _
      m.lt_add_one ((Submodule.restrictScalars_mem _ _ _).1 hs)
  let p := ((irrelevantIdeal R A ^ (m + 1)).restrictScalars A).liftQ _ hker ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv A (irrelevantIdeal R A ^ (m + 1))).symm.toLinearMap
  have hp (a : Fin m → A) :
      p (Ideal.Quotient.mk _ (∏ i, SymmetricAlgebra.ι A _ (KaehlerDifferential.D R A (a i)))) =
        ⨂ₛ[A] i, KaehlerDifferential.D R A (a i) := by
    rw [← Ideal.Quotient.mk_eq_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply,
      ← SymmetricPower.toSymmetricAlgebra_tprod,
      SymmetricPower.ofSymmetricAlgebra_toSymmetricAlgebra]
  let ρ := ((principalPartsRel R A M m).restrictScalars R).liftQ (deform M θ) hle ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R (principalPartsRel R A M m)).symm.toLinearMap
  have hρ (z : A ⊗[R] M) : ρ (mkQ R A M m z) = deform M θ z := by
    rw [mkQ_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply]
  refine ⟨((TensorProduct.comm A _ _).toLinearMap ∘ₗ p.rTensor M).restrictScalars R ∘ₗ ρ,
    fun t ↦ ?_⟩
  induction t using KaehlerDifferential.tensorSymmetricPower_inductionOn with
  | tmul_tprod_D x a =>
    rw [ofSymmetricPower_tmul_tprod_D, LinearMap.comp_apply, hρ, deform_list_prod_diagDiff, hθ]
    simp only [LinearMap.restrictScalars_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, hp,
      LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul]
  | add t u ht hu => rw [map_add, map_add, ht, hu]

/-- For `A` formally smooth over `R`, the map `ofSymmetricPower : M ⊗ Symᵐ Ω[A⁄R] → P^m(M)` is
injective, for every `A`-module `M`. -/
theorem ofSymmetricPower_injective [Algebra.FormallySmooth R A] (m : ℕ) :
    Function.Injective (ofSymmetricPower R A M m) :=
  (exists_leftInverse_ofSymmetricPower R A M m).elim fun _ h ↦ h.injective

variable (R A M) in
/-- **The kernel of the order-transition map.** For `A` formally smooth over `R`, the kernel of
`P^(m+1)(M) → P^m(M)` is `M ⊗[A] Sym^(m+1) Ω[A⁄R]`. -/
def kerTransitionEquiv [Algebra.FormallySmooth R A] (m : ℕ) :
    (M ⊗[A] Sym[A]^(m + 1)(Ω[A⁄R])) ≃ₗ[A]
      LinearMap.ker (transition R (A := A) (M := M) m.le_succ) :=
  (LinearEquiv.ofInjective _ (ofSymmetricPower_injective (m + 1))).trans
    (LinearEquiv.ofEq _ _ (range_ofSymmetricPower_succ m))

@[simp]
theorem coe_kerTransitionEquiv_apply [Algebra.FormallySmooth R A] {m : ℕ}
    (t : M ⊗[A] Sym[A]^(m + 1)(Ω[A⁄R])) :
    (kerTransitionEquiv R A M m t : PrincipalParts R A M (m + 1)) =
      ofSymmetricPower R A M (m + 1) t :=
  (rfl)

@[simp]
theorem ofSymmetricPower_kerTransitionEquiv_symm [Algebra.FormallySmooth R A] {m : ℕ}
    (z : LinearMap.ker (transition R (A := A) (M := M) m.le_succ)) :
    ofSymmetricPower R A M (m + 1) ((kerTransitionEquiv R A M m).symm z) = z := by
  rw [← coe_kerTransitionEquiv_apply, LinearEquiv.apply_symm_apply]

/-- As an `A`-linear map on `M ⊗[A] Sym^(m+1) Ω[A⁄R]`, the symbol of `D` sends
`x ⊗ da₁ ⋯ daₘ₊₁` to `[⋯[D, a₁], …, aₘ₊₁] x`. -/
theorem symbol_kerTransitionEquiv_tmul_tprod_D [Algebra.FormallySmooth R A] {m : ℕ}
    (D : differentialOperators R A M N (m + 1)) (x : M) (a : Fin (m + 1) → A) :
    symbol R A M N m D (kerTransitionEquiv R A M m
      (x ⊗ₜ (⨂ₛ[A] i, KaehlerDifferential.D R A (a i)))) =
        commutatorSymbol R A M N (m + 1) D a x := by
  rw [symbol_apply, coe_kerTransitionEquiv_apply, lift_ofSymmetricPower_tmul_tprod_D]

/-- Principal parts of a projective module over a formally smooth algebra are projective. -/
instance instProjective [Algebra.FormallySmooth R A] [Module.Projective A M] (m : ℕ) :
    Module.Projective A (PrincipalParts R A M m) := by
  induction m with
  | zero => exact .of_equiv (zeroEquiv R A M).symm
  | succ m ih =>
    exact .of_equiv ((exact_ofSymmetricPower_transition m).splitSurjectiveEquiv
      (ofSymmetricPower_injective (m + 1))
      ⟨_, (Module.projective_lifting_property _ .id
        (transition_surjective m.le_succ)).choose_spec⟩).val.symm

/-- **Every symbol is attained.** For `A` formally smooth over `R` and `M` projective, every
`A`-linear map from the kernel of `P^(m+1)(M) → P^m(M)` to `N` is the symbol of a differential
operator of order at most `m + 1`. -/
theorem symbol_surjective [Algebra.FormallySmooth R A] [Module.Projective A M] (m : ℕ) :
    Function.Surjective (symbol R A M N m) := by
  intro f
  -- A section `s` of the transition map gives the projection `z ↦ z - s (transition z)`.
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (transition R (A := A) (M := M) m.le_succ)
    .id (transition_surjective m.le_succ)
  let r : PrincipalParts R A M (m + 1) →ₗ[A] LinearMap.ker (transition R m.le_succ) :=
    (LinearMap.id - s ∘ₗ transition R m.le_succ).codRestrict _ fun z ↦ by
      simpa [sub_eq_zero] using congr($hs (transition R m.le_succ z)).symm
  have hr (z : LinearMap.ker (transition R (A := A) (M := M) m.le_succ)) : r z = z :=
    Subtype.ext (by simp [r, LinearMap.mem_ker.1 z.property])
  refine ⟨liftEquiv R A M N (m + 1) (f ∘ₗ r), LinearMap.ext fun z ↦ ?_⟩
  rw [symbol_apply, lift_liftEquiv, LinearMap.comp_apply, hr]

/-- For `A` formally smooth over `R` and `M` projective, every `A`-linear map
`σ : M ⊗[A] Sym^(m+1) Ω[A⁄R] → N` is given by `σ (x ⊗ da₁ ⋯ daₘ₊₁) = [⋯[D, a₁], …, aₘ₊₁] x` for a
differential operator `D` of order at most `m + 1`. -/
theorem exists_lift_comp_ofSymmetricPower_eq [Algebra.FormallySmooth R A] [Module.Projective A M]
    {m : ℕ} (σ : M ⊗[A] Sym[A]^(m + 1)(Ω[A⁄R]) →ₗ[A] N) :
    ∃ D : differentialOperators R A M N (m + 1),
      lift D ∘ₗ ofSymmetricPower R A M (m + 1) = σ := by
  obtain ⟨D, hD⟩ := symbol_surjective m (σ ∘ₗ (kerTransitionEquiv R A M m).symm.toLinearMap)
  refine ⟨D, LinearMap.ext fun t ↦ ?_⟩
  simpa using congr($hD (kerTransitionEquiv R A M m t))

end FormallySmooth

end TauCeti.PrincipalParts
