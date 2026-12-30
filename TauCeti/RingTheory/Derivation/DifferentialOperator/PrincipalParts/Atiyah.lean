/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.DifferentialOperator.PrincipalParts.Basic
public import TauCeti.RingTheory.Derivation.PrincipalSymbol
import TauCeti.RingTheory.Kaehler.Basic

/-!
# The Atiyah sequence of first-order principal parts

Let `A` be a commutative algebra over a commutative ring `R` and `M` an `A`-module. The module
`P¹(M) = PrincipalParts R A M 1` of first-order principal parts is an extension of `M` by the
`M`-valued one-forms: the *Atiyah sequence*, or first-jet sequence,

`0 → M ⊗[A] Ω[A⁄R] → P¹(M) → M → 0`

is an exact sequence of `A`-modules, for every `M` and with no hypothesis on `A`. The second map is
the counit `jet 1 x ↦ x`. The first map, `TauCeti.PrincipalParts.ofTensorKaehler`, sends `x ⊗ da` to
`jet 1 (a • x) - a • jet 1 x`. For `M = A` it sends `da` to the class of `1 ⊗ a - a ⊗ 1`, so it is
the identification of `Ω[A⁄R]` with `I / I²`, where `I` is the diagonal ideal.

The sequence need not split over `A`. It has the `R`-linear section `jet 1`, and the complementary
`R`-linear retraction `TauCeti.PrincipalParts.toTensorKaehler`, `a • jet 1 x ↦ -x ⊗ da`. This
retraction is natural in `M`, so it is linear for the action of `A` on `P¹(M)` through `M`,
which is the second `A`-module structure of `P¹(M)`. It is what makes the sequence left exact for
an arbitrary `M`.

Under the universal property of `P¹(M)`, restriction to `M ⊗[A] Ω[A⁄R]` takes an operator `D` of
order at most `1` to its symbol `x ⊗ da ↦ D (a • x) - a • D x`
(`TauCeti.PrincipalParts.lift_ofTensorKaehler_tmul_D`), which vanishes exactly when `D` is
`A`-linear (`TauCeti.PrincipalParts.lift_comp_ofTensorKaehler_eq_zero_iff`).

## Main definitions

* `TauCeti.PrincipalParts.ofTensorKaehler`: the inclusion `M ⊗[A] Ω[A⁄R] →ₗ[A] P¹(M)`.
* `TauCeti.PrincipalParts.toTensorKaehler`: its natural `R`-linear retraction.

## Main results

* `TauCeti.PrincipalParts.ofTensorKaehler_injective`,
  `TauCeti.PrincipalParts.exact_ofTensorKaehler_counit` and
  `TauCeti.PrincipalParts.counit_surjective`: exactness of the Atiyah sequence.
* `TauCeti.PrincipalParts.equivProd`: the canonical `R`-linear splitting
  `P¹(M) ≃ₗ[R] M × (M ⊗[A] Ω[A⁄R])` of the Atiyah sequence.
* `TauCeti.PrincipalParts.mapAlgebra_ofTensorKaehler_tmul` and
  `TauCeti.PrincipalParts.map_ofTensorKaehler`: naturality along algebra towers and in the
  module.

## References

* M. F. Atiyah, *Complex analytic connections in fibre bundles*, Trans. Amer. Math. Soc. **85**
  (1957), 181–207, §4.
* A. Grothendieck, *Éléments de géométrie algébrique IV*, Quatrième partie, §16.7.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.PrincipalParts

section Atiyah

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

variable (R A M) in
/-- The inclusion `M ⊗[A] Ω[A⁄R] → P¹(M)` of the Atiyah sequence, sending `x ⊗ da` to
`jet 1 (a • x) - a • jet 1 x`. It is the commutator symbol of the universal first-order operator
`jet 1`, as a linear map on one-forms. -/
def ofTensorKaehler : M ⊗[A] Ω[A⁄R] →ₗ[A] PrincipalParts R A M 1 :=
  TensorProduct.lift
    (commutatorSymbolDerivation ⟨jet R A M 1, jet_mem_differentialOperators 1⟩ 0
      0).liftKaehlerDifferential.flip

@[simp]
theorem ofTensorKaehler_tmul_D (x : M) (a : A) :
    ofTensorKaehler R A M (x ⊗ₜ[A] KaehlerDifferential.D R A a) =
      jet R A M 1 (a • x) - a • jet R A M 1 x := by
  simp [ofTensorKaehler]

/-- The map `a ⊗ x ↦ x ⊗ da`, which induces the retraction of the Atiyah sequence up to sign. -/
private def tmulD : A ⊗[R] M →ₗ[R] M ⊗[A] Ω[A⁄R] :=
  TensorProduct.mapOfCompatibleSMul A R R M Ω[A⁄R] ∘ₗ
    (KaehlerDifferential.D R A).toLinearMap.lTensor M ∘ₗ (TensorProduct.comm R A M).toLinearMap

private theorem tmulD_tmul (a : A) (x : M) :
    tmulD (a ⊗ₜ[R] x) = x ⊗ₜ[A] KaehlerDifferential.D R A a := by
  simp [tmulD]

/-- The Leibniz rule: `a ⊗ x ↦ x ⊗ da` vanishes on second-order diagonal differences. -/
private theorem tmulD_diagDiff_diagDiff (a b : A) (z : A ⊗[R] M) :
    tmulD (diagDiff R a (diagDiff R b z)) = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul c x =>
    simp only [diagDiff_tmul, map_sub, tmulD_tmul, Derivation.leibniz, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    module
  | add y z hy hz => simp only [map_add, hy, hz, add_zero]

private theorem principalPartsRel_one_le_ker_tmulD :
    (principalPartsRel R A M 1).restrictScalars R ≤ LinearMap.ker (tmulD (R := R) (A := A)
      (M := M)) := by
  intro z hz
  rw [Submodule.restrictScalars_mem, principalPartsRel_succ, principalPartsRel_zero] at hz
  simp only [Submodule.map_iSup] at hz
  rw [LinearMap.mem_ker]
  induction hz using Submodule.iSup_induction' with
  | mem a z hz =>
    induction hz using Submodule.iSup_induction' with
    | mem b z hz =>
      obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := hz
      exact tmulD_diagDiff_diagDiff a b z
    | zero => exact map_zero _
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | zero => exact map_zero _
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]

variable (R A M) in
/-- The natural `R`-linear retraction `P¹(M) → M ⊗[A] Ω[A⁄R]` of the inclusion of the Atiyah
sequence, sending `a • jet 1 x` to `-x ⊗ da`. It is not `A`-linear in general. -/
def toTensorKaehler : PrincipalParts R A M 1 →ₗ[R] M ⊗[A] Ω[A⁄R] :=
  -((principalPartsRel R A M 1).restrictScalars R).liftQ tmulD principalPartsRel_one_le_ker_tmulD ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R (principalPartsRel R A M 1)).symm.toLinearMap

@[simp]
theorem toTensorKaehler_smul_jet (a : A) (x : M) :
    toTensorKaehler R A M (a • jet R A M 1 x) = -(x ⊗ₜ[A] KaehlerDifferential.D R A a) := by
  rw [← mkQ_tmul, mkQ_apply, toTensorKaehler]
  simp [tmulD_tmul]

@[simp]
theorem toTensorKaehler_jet (x : M) : toTensorKaehler R A M (jet R A M 1 x) = 0 := by
  simpa using toTensorKaehler_smul_jet (R := R) (1 : A) x

/-- The failure of the retraction to be `A`-linear: its commutator with `a` is
`z ↦ -(counit R A M 1 z ⊗ da)`. -/
theorem toTensorKaehler_smul (a : A) (z : PrincipalParts R A M 1) :
    toTensorKaehler R A M (a • z) =
      a • toTensorKaehler R A M z - counit R A M 1 z ⊗ₜ[A] KaehlerDifferential.D R A a := by
  induction z using induction_on with
  | smul_jet b x =>
    simp only [smul_smul, toTensorKaehler_smul_jet, Derivation.leibniz, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, map_smul, counit_jet, ← TensorProduct.smul_tmul']
    module
  | add y z hy hz =>
    simp only [smul_add, map_add, hy, hz, TensorProduct.add_tmul]
    abel

/-- The retraction is a left inverse of the inclusion of the Atiyah sequence. -/
@[simp]
theorem toTensorKaehler_ofTensorKaehler (t : M ⊗[A] Ω[A⁄R]) :
    toTensorKaehler R A M (ofTensorKaehler R A M t) = t := by
  induction t using KaehlerDifferential.tensorInductionOn with
  | tmul_D x a => simp
  | add t u ht hu => rw [map_add, map_add, ht, hu]

/-- Every first-order principal part is the jet of its value plus an `M`-valued one-form. -/
theorem jet_counit_add_ofTensorKaehler_toTensorKaehler (z : PrincipalParts R A M 1) :
    jet R A M 1 (counit R A M 1 z) + ofTensorKaehler R A M (toTensorKaehler R A M z) = z := by
  induction z using induction_on with
  | smul_jet a x => simp
  | add y z hy hz =>
    simp only [map_add]
    rw [add_add_add_comm, hy, hz]

/-- **The Atiyah sequence is exact on the left**: the inclusion of the `M`-valued one-forms into
`P¹(M)` is injective for every `A`-module `M`, since `toTensorKaehler` is a retraction of it. -/
theorem ofTensorKaehler_injective : Function.Injective (ofTensorKaehler R A M) :=
  Function.LeftInverse.injective toTensorKaehler_ofTensorKaehler

/-- The one-forms have value zero. -/
@[simp]
theorem counit_ofTensorKaehler (t : M ⊗[A] Ω[A⁄R]) :
    counit R A M 1 (ofTensorKaehler R A M t) = 0 := by
  induction t using KaehlerDifferential.tensorInductionOn with
  | tmul_D x a => simp
  | add t u ht hu => rw [map_add, map_add, ht, hu, add_zero]

/-- **The Atiyah sequence** `0 → M ⊗[A] Ω[A⁄R] → P¹(M) → M → 0` is exact in the middle. It is exact
on the left by `ofTensorKaehler_injective` and on the right by `counit_surjective`. -/
theorem exact_ofTensorKaehler_counit :
    Function.Exact (ofTensorKaehler R A M) (counit R A M 1) := by
  refine fun z ↦ ⟨fun hz ↦ ⟨toTensorKaehler R A M z, ?_⟩, ?_⟩
  · simpa [hz] using jet_counit_add_ofTensorKaehler_toTensorKaehler z
  · rintro ⟨t, rfl⟩
    exact counit_ofTensorKaehler t

/-- Two `M`-valued one-forms have the same image under `ofTensorKaehler` iff they are equal. -/
@[simp]
theorem ofTensorKaehler_inj {t₁ t₂ : M ⊗[A] Ω[A⁄R]} :
    ofTensorKaehler R A M t₁ = ofTensorKaehler R A M t₂ ↔ t₁ = t₂ :=
  ofTensorKaehler_injective.eq_iff

/-- The retraction `toTensorKaehler : P¹(M) → M ⊗[A] Ω[A⁄R]` is surjective. -/
theorem toTensorKaehler_surjective : Function.Surjective (toTensorKaehler R A M) :=
  Function.RightInverse.surjective toTensorKaehler_ofTensorKaehler

variable (R A M) in
/-- The canonical `R`-linear splitting `P¹(M) ≃ₗ[R] M × (M ⊗[A] Ω[A⁄R])` of the Atiyah exact
sequence, sending `z` to `(counit z, toTensorKaehler z)` with inverse
`(m, t) ↦ jet 1 m + ofTensorKaehler t`. -/
def equivProd : PrincipalParts R A M 1 ≃ₗ[R] M × (M ⊗[A] Ω[A⁄R]) :=
  LinearEquiv.ofLinearMap
    ((counit R A M 1).restrictScalars R |>.prod (toTensorKaehler R A M))
    ((jet R A M 1).coprod ((ofTensorKaehler R A M).restrictScalars R))
    (by
      ext x : 2
      · simp
      · simp)
    (by
      ext z
      simp [jet_counit_add_ofTensorKaehler_toTensorKaehler])

/-- Forward evaluation of `TauCeti.PrincipalParts.equivProd`. -/
@[simp]
theorem equivProd_apply (z : PrincipalParts R A M 1) :
    equivProd R A M z = (counit R A M 1 z, toTensorKaehler R A M z) :=
  (rfl)

/-- Inverse evaluation of `TauCeti.PrincipalParts.equivProd`. -/
@[simp]
theorem equivProd_symm_apply (p : M × (M ⊗[A] Ω[A⁄R])) :
    (equivProd R A M).symm p = jet R A M 1 p.1 + ofTensorKaehler R A M p.2 :=
  (rfl)

/-- For `M = A` the inclusion of the Atiyah sequence sends `da` to the class of `1 ⊗ a - a ⊗ 1`,
which is the identification of `Ω[A⁄R]` with `I / I²` for the diagonal ideal `I`. -/
theorem selfEquiv_ofTensorKaehler_one_tmul_D (a : A) :
    selfEquiv R A 1 (ofTensorKaehler R A A (1 ⊗ₜ[A] KaehlerDifferential.D R A a)) =
      Ideal.Quotient.mk _ (1 ⊗ₜ[R] a - a ⊗ₜ[R] 1) := by
  simp [← mkQ_tmul]

/-- For `M = A`, and after identifying `A ⊗[A] Ω[A⁄R]` with `Ω[A⁄R]`, the inclusion of the Atiyah
sequence is the inclusion of the first summand in the canonical splitting
`P¹(A) ≃ Ω[A⁄R] × A`. -/
@[simp]
theorem oneEquiv_ofTensorKaehler (t : A ⊗[A] Ω[A⁄R]) :
    oneEquiv R A (ofTensorKaehler R A A t) = (TensorProduct.lid A _ t, 0) := by
  induction t using KaehlerDifferential.tensorInductionOn with
  | tmul_D b a => simp
  | add t u ht hu => rw [map_add, map_add, ht, hu, map_add, Prod.mk_add_mk, add_zero]

/-! ### Naturality -/

section Naturality

variable {M' : Type*} [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']

/-- The inclusion of the one-forms is natural along an algebra tower `R → A → B` and an `A`-linear
map from `M` to a `B`-module. -/
@[simp]
theorem mapAlgebra_ofTensorKaehler_tmul {B M_B : Type*} [CommRing B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] [AddCommGroup M_B] [Module R M_B] [Module A M_B] [Module B M_B]
    [IsScalarTower A B M_B] [IsScalarTower R B M_B] (fM : M →ₗ[A] M_B) (x : M) (ω : Ω[A⁄R]) :
    mapAlgebra R B fM 1 (ofTensorKaehler R A M (x ⊗ₜ[A] ω)) =
      ofTensorKaehler R B M_B (fM x ⊗ₜ[B] KaehlerDifferential.map R R A B ω) := by
  induction ω using KaehlerDifferential.inductionOn generalizing x with
  | D a => simp [algebraMap_smul]
  | smul a ω ih =>
    rw [← TensorProduct.smul_tmul, ih]
    simp [TensorProduct.smul_tmul]
  | add ω η hω hη => simp only [TensorProduct.tmul_add, map_add, hω, hη]

/-- The inclusion of the one-forms is natural in the module. -/
@[simp]
theorem map_ofTensorKaehler (φ : M →ₗ[A] M') (t : M ⊗[A] Ω[A⁄R]) :
    map R φ 1 (ofTensorKaehler R A M t) = ofTensorKaehler R A M' (φ.rTensor Ω[A⁄R] t) := by
  induction t using KaehlerDifferential.tensorInductionOn with
  | tmul_D x a => simp
  | add t u ht hu => simp only [map_add, ht, hu]

/-- The retraction onto the one-forms is natural in the module. For `φ` the multiplication by
`a : A` on `M`, this says that it is linear for the action of `A` on `P¹(M)` through `M`. -/
@[simp]
theorem toTensorKaehler_map (φ : M →ₗ[A] M') (z : PrincipalParts R A M 1) :
    toTensorKaehler R A M' (map R φ 1 z) = φ.rTensor Ω[A⁄R] (toTensorKaehler R A M z) := by
  induction z using induction_on with
  | smul_jet a x => simp
  | add y z hy hz => simp only [map_add, hy, hz]

end Naturality

/-! ### The symbol of a first-order operator -/

section Symbol

variable {N : Type*} [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- Restricting the factorization of an operator `D` of order at most `1` to the one-forms gives its
symbol: the value at `x ⊗ da` is the commutator of `D` with `a`, evaluated at `x`. -/
theorem lift_ofTensorKaehler_tmul_D (D : differentialOperators R A M N 1) (x : M) (a : A) :
    lift D (ofTensorKaehler R A M (x ⊗ₜ[A] KaehlerDifferential.D R A a)) =
      commutatorSymbol R A M N 1 D (fun _ ↦ a) x := by
  simp

/-- The symbol of an operator of order at most `1` vanishes exactly when the operator has order
`0`, that is, when it is `A`-linear. -/
theorem lift_comp_ofTensorKaehler_eq_zero_iff (D : differentialOperators R A M N 1) :
    lift D ∘ₗ ofTensorKaehler R A M = 0 ↔ (D : M →ₗ[R] N) ∈ differentialOperators R A M N 0 := by
  rw [← commutatorSymbol_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ LinearMap.ext fun t ↦ ?_⟩
  · ext a x
    have ha : a = fun _ ↦ a 0 := funext fun i ↦ congrArg a (Fin.fin_one_eq_zero i)
    rw [ha, ← lift_ofTensorKaehler_tmul_D]
    exact congr($h _)
  · induction t using KaehlerDifferential.tensorInductionOn with
    | tmul_D x a => rw [LinearMap.comp_apply, lift_ofTensorKaehler_tmul_D, h]; simp
    | add t u ht hu => rw [map_add, map_add, ht, hu]

end Symbol

end Atiyah

end TauCeti.PrincipalParts
