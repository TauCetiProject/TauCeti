/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.Derivation.DifferentialOperator.PrincipalParts.Symbol.Basic
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.SymmetricPower.Algebra
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Derivation.FormallySmooth
import TauCeti.RingTheory.GradedAlgebra.Degree.Filtration
import TauCeti.RingTheory.Ideal.Operations.FinsetProd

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
* `TauCeti.PrincipalParts.instProjective`: principal parts of a projective module are projective.
  So `TauCeti.PrincipalParts.symbol_surjective` applies: every possible symbol is attained.
* `TauCeti.PrincipalParts.exists_lift_comp_ofSymmetricPower_eq`: the same statement for `A`-linear
  maps on `M ⊗[A] Sym^(m+1) Ω[A⁄R]`.

## Implementation notes

The usual proof of injectivity uses that the diagonal ideal of a smooth algebra is locally generated
by a regular sequence. Instead we construct a retraction of `ofSymmetricPower` directly. Let `I` be
the irrelevant ideal of `Sym Ω[A⁄R]`. For `m ≥ 1`, formal smoothness lifts the algebra map
`a ↦ a - da` into `Sym Ω[A⁄R] / I²` to an algebra map `θ` into `Sym Ω[A⁄R] / I^(m+1)`; for `m = 0`
we have `Sym Ω[A⁄R] / I = A`, and `θ` is the structure map. The map `a ⊗ x ↦ θ a ⊗ x` turns the
diagonal difference of `a` into multiplication by `a - θ a`, which has leading term `da`. So it
vanishes on the relations of order `m`, and its component of degree `m` sends the image of
`x ⊗ da₁ ⋯ daₘ` in `P^m(M)` back to `x ⊗ da₁ ⋯ daₘ`.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Quatrième partie, §§16.7–16.8 and 16.10.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.PrincipalParts

section DiagDiff

/-! Let `θ` be a map from `A` to an `A`-algebra `Q`, and let `g : A ⊗[R] M → Q ⊗[A] M` be
semilinear along `θ` with `g (1 ⊗ x) = 1 ⊗ x`, that is, `g (a ⊗ x) = θ a ⊗ x`. Then `g` turns
diagonal differences into multiplications by `a - θ a`. -/

variable {R A M Q : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [CommRing Q] [Algebra R Q] [Algebra A Q] [IsScalarTower R A Q]
  {θ : A → Q} {g : A ⊗[R] M →ₗ[R] Q ⊗[A] M}

/-- `g` turns the diagonal difference of `a` into multiplication by `a - θ a`. -/
private theorem map_diagDiff (hg : ∀ a z, g (a • z) = θ a • g z)
    (hg_one : ∀ x, g (1 ⊗ₜ x) = 1 ⊗ₜ x) (a : A) (z : A ⊗[R] M) :
    g (diagDiff R a z) = (algebraMap A Q a - θ a) • g z := by
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    have h (y : M) : g (b ⊗ₜ y) = θ b ⊗ₜ y := by
      simpa [TensorProduct.smul_tmul', hg_one] using hg b (1 ⊗ₜ y)
    rw [diagDiff_tmul, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_sub, hg, h, h]
    simp [TensorProduct.smul_tmul', sub_mul, TensorProduct.sub_tmul, Algebra.smul_def]
  | add y z hy hz => simp only [smul_add, map_add, hy, hz]

/-- `g` sends an iterated diagonal difference of `1 ⊗ x` to the product of the `a - θ a`. -/
private theorem map_list_prod_diagDiff (hg : ∀ a z, g (a • z) = θ a • g z)
    (hg_one : ∀ x, g (1 ⊗ₜ x) = 1 ⊗ₜ x) {m : ℕ} (a : Fin m → A) (x : M) :
    g ((List.ofFn fun i ↦ diagDiff R (a i)).prod (1 ⊗ₜ x)) =
      (∏ i, (algebraMap A Q (a i) - θ (a i))) ⊗ₜ x := by
  induction m with
  | zero => simp [hg_one]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, map_diagDiff hg hg_one, ih,
      Fin.prod_univ_succ, TensorProduct.smul_tmul', smul_eq_mul]

/-- If the elements `a - θ a` lie in an ideal with vanishing `(m + 1)`-st power, then `g` vanishes
on the relations of order `m`. -/
private theorem principalPartsRel_le_ker (hg : ∀ a z, g (a • z) = θ a • g z)
    (hg_one : ∀ x, g (1 ⊗ₜ x) = 1 ⊗ₜ x) {J : Ideal Q} {m : ℕ} (hJ : J ^ (m + 1) = ⊥)
    (hθ : ∀ a, algebraMap A Q a - θ a ∈ J) :
    (principalPartsRel R A M m).restrictScalars R ≤ LinearMap.ker g := by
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
    rw [map_list_prod_diagDiff hg hg_one, h, TensorProduct.zero_tmul]
  | zero => exact map_zero _
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul a z _ hz => rw [hg, hz, smul_zero]

end DiagDiff

section FormallySmooth

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

variable (R A) in
/-- The irrelevant ideal of `Sym Ω[A⁄R]`. -/
private abbrev irrelevantIdeal : Ideal (SymmetricAlgebra A Ω[A⁄R]) :=
  (HomogeneousIdeal.irrelevant (SymmetricAlgebra.homogeneousSubmodule A Ω[A⁄R])).toIdeal

variable (R A) in
/-- For `A` formally smooth, there is an algebra map `θ` from `A` into the truncated symmetric
algebra `Sym Ω[A⁄R] / I ^ (m + 1)` such that the elements `a - θ a` lie in `I`, and the product of
`m` of them is the product of the differentials `da`. For `m ≥ 1`, `θ` lifts the algebra map
`a ↦ a - da` into `Sym Ω[A⁄R] / I ^ 2`, so `a - θ a` has leading term `da`. For `m = 0` the
structure map is such a `θ`, and the products are empty. -/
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
  have h := Finset.univ.prod_sub_prod_mem_pow_card_succ (fun i _ ↦ hθJ (a i))
    fun i _ ↦ hθδ (a i)
  rw [Finset.card_fin, hJ, Ideal.mem_bot, sub_eq_zero] at h
  simpa only [hδ, map_prod] using h

variable (R A) in
/-- The projection of `Sym Ω[A⁄R]` to its degree-`m` component `Symᵐ Ω[A⁄R]` factors through the
truncated symmetric algebra `Sym Ω[A⁄R] / I ^ (m + 1)`. It sends a product of `m` differentials to
their symmetric tensor. -/
private theorem exists_linearMap_mk_prod_ι_eq (m : ℕ) :
    ∃ p : (SymmetricAlgebra A Ω[A⁄R] ⧸ irrelevantIdeal R A ^ (m + 1)) →ₗ[A] Sym[A]^m Ω[A⁄R],
      ∀ a : Fin m → A, p (Ideal.Quotient.mk _
        (∏ i, SymmetricAlgebra.ι A _ (KaehlerDifferential.D R A (a i)))) =
          ⨂ₛ[A] i, KaehlerDifferential.D R A (a i) := by
  let 𝒮 := SymmetricAlgebra.homogeneousSubmodule A Ω[A⁄R]
  let q : SymmetricAlgebra A Ω[A⁄R] →ₗ[A] Sym[A]^m Ω[A⁄R] :=
    (SymmetricPower.equivHomogeneous m).symm.toLinearMap ∘ₗ
      DirectSum.component A ℕ (fun n ↦ 𝒮 n) m ∘ₗ (DirectSum.decomposeLinearEquiv 𝒮).toLinearMap
  have hq (s : SymmetricAlgebra A Ω[A⁄R]) :
      q s = (SymmetricPower.equivHomogeneous m).symm (DirectSum.decompose 𝒮 s m) := by
    simp only [q, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      DirectSum.decomposeLinearEquiv_apply, ← DirectSum.apply_eq_component]
  have hker : (irrelevantIdeal R A ^ (m + 1)).restrictScalars A ≤ LinearMap.ker q := by
    intro s hs
    have hs' := (GradedAlgebra.mem_degreeIdeal_iff _ _ _ _ _).1 <|
      GradedAlgebra.irrelevant_pow_le_degreeIdeal 𝒮 (Nat.castAddMonoidHom ℤ) (by simp) (by simp)
        (m + 1) ((Submodule.restrictScalars_mem _ _ _).1 hs)
    rw [LinearMap.mem_ker, hq, LinearEquiv.map_eq_zero_iff, ← ZeroMemClass.coe_eq_zero]
    exact (DirectSum.mem_degreeTail_iff _ _).1 hs' m (by simp)
  refine ⟨((irrelevantIdeal R A ^ (m + 1)).restrictScalars A).liftQ q hker ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv A (irrelevantIdeal R A ^ (m + 1))).symm.toLinearMap,
    fun a ↦ ?_⟩
  rw [← Ideal.Quotient.mk_eq_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply, hq,
    ← SymmetricPower.toSymmetricAlgebra_tprod, ← SymmetricPower.coe_equivHomogeneous_apply,
    DirectSum.decompose_coe, DirectSum.of_eq_same, LinearEquiv.symm_apply_apply]

variable (R A M) in
/-- For `A` formally smooth over `R`, the map `ofSymmetricPower : M ⊗ Symᵐ Ω[A⁄R] → P^m(M)` has an
`R`-linear retraction. For `m = 1` such a retraction exists for every `A`, by
`toTensorKaehler_ofTensorKaehler`. -/
theorem exists_leftInverse_ofSymmetricPower [Algebra.FormallySmooth R A] (m : ℕ) :
    ∃ ρ : PrincipalParts R A M m →ₗ[R] M ⊗[A] Sym[A]^m Ω[A⁄R],
      Function.LeftInverse ρ (ofSymmetricPower R A M m) := by
  obtain ⟨θ, hθJ, hθ⟩ := exists_algHom_prod_sub_eq R A m
  -- The map `a ⊗ x ↦ θ a ⊗ x`, which is semilinear along `θ`.
  let g : A ⊗[R] M →ₗ[R] (SymmetricAlgebra A Ω[A⁄R] ⧸ irrelevantIdeal R A ^ (m + 1)) ⊗[A] M :=
    (TensorProduct.mapOfCompatibleSMul A R (_ ⧸ irrelevantIdeal R A ^ (m + 1)) _ M).restrictScalars
      R ∘ₗ θ.toLinearMap.rTensor M
  have hg (a : A) (z : A ⊗[R] M) : g (a • z) = θ a • g z := by
    simp only [g, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      AlgHom.rTensor_toLinearMap_apply_smul, map_smul]
  have hg_one (x : M) : g (1 ⊗ₜ x) = 1 ⊗ₜ x := by
    simp only [g, LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, map_one, TensorProduct.mapOfCompatibleSMul_tmul]
  have hle := principalPartsRel_le_ker (m := m) hg hg_one
    (by rw [← Ideal.map_pow, Ideal.map_quotient_self]) hθJ
  obtain ⟨p, hp⟩ := exists_linearMap_mk_prod_ι_eq R A m
  let ρ := ((principalPartsRel R A M m).restrictScalars R).liftQ g hle ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R (principalPartsRel R A M m)).symm.toLinearMap
  have hρ (z : A ⊗[R] M) : ρ (mkQ R A M m z) = g z := by
    rw [mkQ_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply]
  refine ⟨((TensorProduct.comm A _ _).toLinearMap ∘ₗ p.rTensor M).restrictScalars R ∘ₗ ρ,
    fun t ↦ ?_⟩
  induction t using TensorProduct.inductionOn_symmetricPower_kaehlerDifferential with
  | tmul_tprod_D x a =>
    rw [ofSymmetricPower_tmul_tprod_D, LinearMap.comp_apply, hρ, map_list_prod_diagDiff hg hg_one,
      hθ]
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
  (exact_ofSymmetricPower_transition m).linearEquivOfInjective (ofSymmetricPower_injective (m + 1))

@[simp]
theorem coe_kerTransitionEquiv_apply [Algebra.FormallySmooth R A] {m : ℕ}
    (t : M ⊗[A] Sym[A]^(m + 1)(Ω[A⁄R])) :
    (kerTransitionEquiv R A M m t : PrincipalParts R A M (m + 1)) =
      ofSymmetricPower R A M (m + 1) t := by
  simp [kerTransitionEquiv]

@[simp]
theorem ofSymmetricPower_kerTransitionEquiv_symm [Algebra.FormallySmooth R A] {m : ℕ}
    (z : LinearMap.ker (transition R (A := A) (M := M) m.le_succ)) :
    ofSymmetricPower R A M (m + 1) ((kerTransitionEquiv R A M m).symm z) = z := by
  simp [kerTransitionEquiv]

/-- Principal parts of a projective module over a formally smooth algebra are projective. -/
instance instProjective [Algebra.FormallySmooth R A] [Module.Projective A M] (m : ℕ) :
    Module.Projective A (PrincipalParts R A M m) := by
  induction m with
  | zero => exact .of_equiv (zeroEquiv R A M).symm
  | succ m ih =>
    let : AddCommGroup M := Module.addCommMonoidToAddCommGroup A
    obtain ⟨e, -⟩ := Function.Exact.exists_linearEquiv_prod_of_projective
      (f := ofSymmetricPower R A M (m + 1)) (exact_ofSymmetricPower_transition m)
      (ofSymmetricPower_injective (m + 1)) (transition_surjective m.le_succ)
    exact .of_equiv e.symm

/-- For `A` formally smooth over `R` and `P^m(M)` projective, for instance for `M` projective, every
`A`-linear map `σ : M ⊗[A] Sym^(m+1) Ω[A⁄R] → N` is given by
`σ (x ⊗ da₁ ⋯ daₘ₊₁) = [⋯[D, a₁], …, aₘ₊₁] x` for a differential operator `D` of order at most
`m + 1`. -/
theorem exists_lift_comp_ofSymmetricPower_eq [Algebra.FormallySmooth R A] {m : ℕ}
    [Module.Projective A (PrincipalParts R A M m)] (σ : M ⊗[A] Sym[A]^(m + 1)(Ω[A⁄R]) →ₗ[A] N) :
    ∃ D : differentialOperators R A M N (m + 1),
      lift D ∘ₗ ofSymmetricPower R A M (m + 1) = σ := by
  obtain ⟨D, hD⟩ := symbol_surjective m (σ ∘ₗ (kerTransitionEquiv R A M m).symm.toLinearMap)
  refine ⟨D, LinearMap.ext fun t ↦ ?_⟩
  simpa using congr($hD (kerTransitionEquiv R A M m t))

end FormallySmooth

end TauCeti.PrincipalParts
