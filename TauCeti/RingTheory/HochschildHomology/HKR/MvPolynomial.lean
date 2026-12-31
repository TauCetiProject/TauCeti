/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.RingTheory.HochschildHomology.HKR.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero
import TauCeti.LinearAlgebra.ExteriorPower.Semilinear
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Commutative
import TauCeti.RingTheory.HochschildHomology.Bar.Koszul
import TauCeti.RingTheory.HochschildHomology.Bar.Tensor
import TauCeti.RingTheory.KoszulComplex.Resolution

/-!
# The Hochschild–Kostant–Rosenberg theorem for polynomial algebras

Let `k` be a commutative ring and `P = k[X₁, …, Xₘ]`, with enveloping algebra `Pᵉ = P ⊗[k] Pᵐᵒᵖ`.
This file proves that the antisymmetrization map `εⱼ : Ωʲ → HHⱼ(P, P)` is bijective in every degree
`j`. No hypothesis on `k` is needed; in particular `j!` need not be invertible.

The comparison map `ι : K(P) → B•(P)` from the Koszul resolution of the diagonal to the bar
resolution (`MvPolynomial.diagonalKoszulBarMap`) is a homotopy equivalence of complexes of
`Pᵉ`-modules, so it induces a quasi-isomorphism `P ⊗_{Pᵉ} K(P) → P ⊗_{Pᵉ} B•(P) ≅ C•(P, P)`. The
differentials of `P ⊗_{Pᵉ} K(P)` vanish, because `Xᵢ ⊗ 1 - 1 ⊗ Xᵢ` acts as zero on `P`. Hence every
element of `P ⊗_{Pᵉ} ⋀ʲ (Pᵉ)ᵐ` has a class in `HHⱼ(P, P)`, and taking classes is bijective. On
`p ⊗ (e_{i₁} ∧ ⋯ ∧ e_{iⱼ})` the class is `εⱼ(p dX_{i₁} ∧ ⋯ ∧ dX_{iⱼ})`. So the class map is `εⱼ`
composed with the surjection `P ⊗_{Pᵉ} ⋀ʲ (Pᵉ)ᵐ → Ωʲ` sending `eᵢ` to `dXᵢ`, and `εⱼ` is bijective.

The theorem for all smooth algebras is `TauCeti.formsToHochschildCommHomology_bijective`, which is
deduced from this case.

## Main results

* `TauCeti.formsToHochschildCommHomology_mvPolynomial_bijective`: `εⱼ` is bijective for
  `k[X₁, …, Xₘ]`.

## References

* G. Hochschild, B. Kostant, A. Rosenberg, *Differential forms on regular affine algebras*,
  Trans. Amer. Math. Soc. 102 (1962).
* J.-L. Loday, *Cyclic Homology*, §3.2.
* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §9.
-/

public section

noncomputable section

open CategoryTheory Function MvPolynomial
open MulOpposite (op)
open scoped KaehlerDifferential TensorProduct

universe u

namespace TauCeti

-- The right action `p (a ⊗ op b) = b p a` of the enveloping algebra on `P`.
attribute [local instance 10] envelopingRightModule
attribute [local instance] isScalarTower_envelopingRightModule

variable (k : Type u) [CommRing k] (m : ℕ)

local notation "P" => MvPolynomial (Fin m) k
local notation "E" => MvPolynomial (Fin m) k ⊗[k] (MvPolynomial (Fin m) k)ᵐᵒᵖ

/-! ### From the Koszul terms to differential forms -/

/-- The map `(Pᵉ)ᵐ → Ω[P⁄k]`, `eᵢ ↦ dXᵢ`, semilinear over the multiplication `Pᵉ → P`. -/
private def basisToForms :
    (Fin m → E) →ₛₗ[(Algebra.TensorProduct.lmulOp k P : E →+* P)] Ω[P⁄k] :=
  (Fintype.linearCombination P fun i ↦ KaehlerDifferential.D k P (X i)) ∘ₛₗ
    (Algebra.TensorProduct.lmulOp k P : E →+* P).toSemilinearMap.compLeftSemilinear (Fin m)

private theorem basisToForms_single (i : Fin m) :
    basisToForms k m (Pi.single i 1) = KaehlerDifferential.D k P (X i) := by
  rw [basisToForms, LinearMap.comp_apply, Fintype.linearCombination_apply,
    Fintype.sum_eq_single i fun l hl ↦ by simp [hl]]
  simp

/-- The map `P ⊗_{Pᵉ} ⋀ʲ (Pᵉ)ᵐ → Ωʲ`, `p ⊗ (e_{i₁} ∧ ⋯ ∧ e_{iⱼ}) ↦ p dX_{i₁} ∧ ⋯ ∧ dX_{iⱼ}`. -/
private def koszulToForms (j : ℕ) :
    BalancedTensorProduct k E P (⋀[E]^j (Fin m → E)) →ₗ[k] ⋀[P]^j (Ω[P⁄k]) :=
  BalancedTensorProduct.lift
    (LinearMap.mk₂ k (fun p w ↦ p • exteriorPower.semilinearMap j (basisToForms k m) w)
      (fun p q w ↦ add_smul p q _) (fun c p w ↦ smul_assoc c p _)
      (fun p v w ↦ by rw [map_add, smul_add])
      (fun c p w ↦ by
        rw [← algebraMap_smul E c w, map_smulₛₗ, RingHom.coe_coe, AlgHom.commutes,
          algebraMap_smul, smul_comm]))
    fun e p w ↦ by
      rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply, envelopingRightModule_op_smul_eq_lmulOp_smul,
        map_smulₛₗ, smul_assoc, smul_comm, RingHom.coe_coe]

private theorem koszulToForms_tmul (j : ℕ) (p : P) (w : ⋀[E]^j (Fin m → E)) :
    koszulToForms k m j (BalancedTensorProduct.tmul k E p w) =
      p • exteriorPower.semilinearMap j (basisToForms k m) w := by
  rw [koszulToForms, BalancedTensorProduct.lift_tmul, LinearMap.mk₂_apply]

private theorem koszulToForms_tmul_ιMulti (j : ℕ) (p : P) (i : Fin j → Fin m) :
    koszulToForms k m j (BalancedTensorProduct.tmul k E p
        (exteriorPower.ιMulti E j fun q ↦ Pi.single (i q) 1)) =
      p • exteriorPower.ιMulti P j fun q ↦ KaehlerDifferential.D k P (X (i q)) := by
  rw [koszulToForms_tmul, exteriorPower.semilinearMap_ιMulti]
  simp only [comp_def, basisToForms_single]

private theorem koszulToForms_surjective (j : ℕ) : Surjective (koszulToForms k m j) := by
  intro ω
  -- `Ωʲ` is spanned by the wedges of the differentials of the variables.
  have hω : ω ∈ Submodule.span P (Set.range (exteriorPower.ιMulti_family P j
      (KaehlerDifferential.mvPolynomialBasis k (Fin m)))) :=
    exteriorPower.ιMulti_family_span_of_span P
      (KaehlerDifferential.mvPolynomialBasis k (Fin m)).span_eq ▸ Submodule.mem_top
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    refine ⟨_, (koszulToForms_tmul_ιMulti k m j 1
      (Set.powersetCard.ofFinEmbEquiv.symm s)).trans ?_⟩
    simp only [one_smul, ← KaehlerDifferential.mvPolynomialBasis_apply,
      exteriorPower.ιMulti_family, comp_def]
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | smul p x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    clear * -
    induction a using BalancedTensorProduct.induction_on with
    | ha a b ha hb =>
      obtain ⟨a', ha⟩ := ha
      obtain ⟨b', hb⟩ := hb
      exact ⟨a' + b', by rw [map_add, map_add, smul_add, ha, hb]⟩
    | ht q w => exact ⟨BalancedTensorProduct.tmul k E (p * q) w, by
        rw [koszulToForms_tmul, koszulToForms_tmul, mul_smul]⟩

/-! ### The complex `P ⊗_{Pᵉ} K(P)` -/

/-- The differential of the Koszul resolution vanishes after tensoring with `P` over `Pᵉ`. -/
private theorem tmul_koszulDifferential (j : ℕ) (p : P) (w : ⋀[E]^(j + 1) (Fin m → E)) :
    BalancedTensorProduct.tmul k E p (koszulDifferential (diagonalFunctional k m) j w) = 0 := by
  -- `P` is a `Pᵉ`-algebra through the multiplication, so the balanced tensor product is the tensor
  -- product over the commutative ring `Pᵉ`.
  let := Algebra.TensorProduct.algebraEnveloping k P
  have := Algebra.TensorProduct.isScalarTower_enveloping_self (k := k) (A := P)
  have : IsCentralScalar E P := ⟨fun e p ↦
    (envelopingRightModule_op_smul_eq_lmulOp_smul k e p).trans (Algebra.smul_def (R := E) e p).symm⟩
  have (i : ℕ) : IsScalarTower k E (⋀[E]^i (Fin m → E)) := inferInstance
  rw [← (BalancedTensorProduct.tensorProductEquiv k E P _).map_eq_zero_iff,
    BalancedTensorProduct.tensorProductEquiv_tmul]
  rw [← LinearMap.lTensor_tmul,
    lTensor_koszulDifferential_eq_zero (diagonalFunctional_smul_eq_zero k m), LinearMap.zero_apply]

/-- The complex `P ⊗_{Pᵉ} K(P)`. -/
private abbrev koszulTensor : ChainComplex (ModuleCat.{u} k) ℕ :=
  (((BalancedTensorProduct.functor k E).obj (.of Eᵐᵒᵖ P)).mapHomologicalComplex (.down ℕ)).obj
    (diagonalKoszulComplex k m)

/-- The terms of `P ⊗_{Pᵉ} K(P)` are the balanced tensor products `P ⊗_{Pᵉ} ⋀ʲ (Pᵉ)ᵐ`. -/
-- The term of degree `j` of `K(P)` is `⋀ʲ (Pᵉ)ᵐ` by definition (`diagonalKoszulComplex_X`), so the
-- identity is an equivalence between them.
private abbrev koszulTensorXIso (j : ℕ) :
    (koszulTensor k m).X j ≅ ModuleCat.of k (BalancedTensorProduct k E P (⋀[E]^j (Fin m → E))) :=
  BalancedTensorProduct.tensorObjIsoOfLinearEquiv k (X := .of Eᵐᵒᵖ P)
    (Y := (diagonalKoszulComplex k m).X j) (N := ⋀[E]^j (Fin m → E)) (.refl _ P) (.refl _ _)

/-- For a map `φ` from a term of `K(P)` to a module identified with `N`, the map `P ⊗_{Pᵉ} φ` sends
`p ⊗ w` to `p ⊗ φ w`. -/
private theorem tensorHom_koszulTensorXIso_inv_tmul {j : ℕ} {Y : ModuleCat.{u} E} {N : Type u}
    [AddCommGroup N] [Module k N] [Module E N] [IsScalarTower k E N] (e : Y ≃ₗ[E] N)
    (φ : (diagonalKoszulComplex k m).X j ⟶ Y) (p : P) (w : ⋀[E]^j (Fin m → E)) :
    (BalancedTensorProduct.tensorObjIsoOfLinearEquiv k (X := .of Eᵐᵒᵖ P) (.refl _ P) e).hom
        (BalancedTensorProduct.tensorHom k (𝟙 (.of Eᵐᵒᵖ P)) φ
          ((koszulTensorXIso k m j).inv (BalancedTensorProduct.tmul k E p w))) =
      BalancedTensorProduct.tmul k E p (e (φ.hom w)) := by
  -- The term of degree `j` of `K(P)` is `⋀ʲ (Pᵉ)ᵐ` by definition (`diagonalKoszulComplex_X`), and
  -- that of `P ⊗_{Pᵉ} K(P)` is the value of the functor `P ⊗_{Pᵉ} -` at it. In `ψ` and in both
  -- `rfl`s below, `φ` is read as a map out of `⋀ʲ (Pᵉ)ᵐ` in this way.
  let ψ : ⋀[E]^j (Fin m → E) →ₗ[E] N := e.toLinearMap ∘ₗ φ.hom
  have h := (Iso.inv_comp_eq (koszulTensorXIso k m j)).2
    (BalancedTensorProduct.tensorObjIsoOfLinearEquiv_hom_naturality k (X := .of Eᵐᵒᵖ P)
      (X' := .of Eᵐᵒᵖ P) (.refl _ P) (.refl E (⋀[E]^j (Fin m → E))) (.refl _ P) e (g := 𝟙 _)
      (h := φ) (f := .id) (f' := ψ) (fun _ ↦ rfl) fun _ ↦ rfl)
  -- The composites in `h` are evaluated at `p ⊗ w` one map at a time. The lemmas for the values on
  -- pure tensors do not rewrite the goal, since its maps compose only after unfolding the terms of
  -- `P ⊗_{Pᵉ} K(P)`, so the steps are composed as terms.
  exact (ConcreteCategory.congr_hom h _).trans (BalancedTensorProduct.map_tmul _ _ _ _ p w)

private theorem koszulTensor_d (i j : ℕ) : (koszulTensor k m).d i j = 0 := by
  by_cases h : j + 1 = i
  · subst h
    rw [← cancel_epi (koszulTensorXIso k m (j + 1)).inv,
      ← cancel_mono (koszulTensorXIso k m j).hom, Limits.comp_zero, Limits.zero_comp]
    refine ModuleCat.hom_ext (BalancedTensorProduct.hom_ext fun p w ↦ ?_)
    -- By definition the differential is the value of the functor `P ⊗_{Pᵉ} -` at `d`.
    refine (tensorHom_koszulTensorXIso_inv_tmul k m (N := ⋀[E]^j (Fin m → E)) (.refl _ _)
      ((diagonalKoszulComplex k m).d (j + 1) j) p w).trans ?_
    exact (congrArg (fun v : ⋀[E]^j (Fin m → E) ↦ BalancedTensorProduct.tmul k E p v)
      (diagonalKoszulComplex_d_apply k m j w)).trans (tmul_koszulDifferential k m j p w)
  · exact (koszulTensor k m).shape i j h

/-- The chain map `P ⊗_{Pᵉ} ι : P ⊗_{Pᵉ} K(P) → P ⊗_{Pᵉ} B•(P) ≅ C•(P, P)`. -/
private def koszulToHochschild : koszulTensor k m ⟶ hochschildChainComplex k P P :=
  (((BalancedTensorProduct.functor k E).obj (.of Eᵐᵒᵖ P)).mapHomologicalComplex (.down ℕ)).map
    (diagonalKoszulBarMap k m) ≫ (hochschildBarTensorIso k P P).hom

private instance : QuasiIso (koszulToHochschild k m) := by
  have : QuasiIso ((((BalancedTensorProduct.functor k E).obj (.of Eᵐᵒᵖ P)).mapHomologicalComplex
      (.down ℕ)).map (diagonalKoszulBarMap k m)) := by
    rw [← diagonalKoszulBarHomotopyEquiv_hom]
    rw [← Functor.mapHomotopyEquiv_hom]
    infer_instance
  unfold koszulToHochschild
  infer_instance

/-- On `p ⊗ (e_{i₁} ∧ ⋯ ∧ e_{iⱼ})` the chain map is the antisymmetrized Hochschild chain. -/
private theorem koszulToHochschild_f_apply (j : ℕ) (p : P) (i : Fin j → Fin m) :
    (koszulToHochschild k m).f j ((koszulTensorXIso k m j).inv
      (BalancedTensorProduct.tmul k E p (exteriorPower.ιMulti E j fun q ↦ Pi.single (i q) 1))) =
      antisymmetrizedHochschildChain k P P j p fun q ↦ X (i q) := by
  rw [← hochschildBarChainsTensorEquiv_tmul_diagonalKoszulBarMap, koszulToHochschild,
    HomologicalComplex.comp_f, hochschildBarTensorIso_hom_f]
  -- By definition the components of the chain map are the values of the functor `P ⊗_{Pᵉ} -`
  -- at `ιⱼ`.
  refine congrArg (hochschildBarChainsTensorEquiv k P P j) ?_
  exact tensorHom_koszulTensorXIso_inv_tmul k m (N := hochschildBarChains k P j) (.refl _ _)
    ((diagonalKoszulBarMap k m).f j) p _

/-! ### The class map -/

/-- The bijection from `P ⊗_{Pᵉ} ⋀ʲ (Pᵉ)ᵐ` onto `HHⱼ(P, P)`: the differentials of `P ⊗_{Pᵉ} K(P)`
vanish, so its terms are its homology. -/
private def koszulClass (j : ℕ) :
    BalancedTensorProduct k E P (⋀[E]^j (Fin m → E)) ≃ₗ[k] hochschildHomology k P P j :=
  ((koszulTensor k m).homologyEquivOfDEqZero rfl rfl (koszulTensorXIso k m j).toLinearEquiv
    (koszulTensor_d k m _ _) (koszulTensor_d k m _ _)).symm ≪≫ₗ
      (asIso (HomologicalComplex.homologyMap (koszulToHochschild k m) j)).toLinearEquiv

/-- The class of `t` is represented by every cycle whose underlying chain is the image of `t`. -/
private theorem koszulClass_apply {j : ℕ} (t : BalancedTensorProduct k E P (⋀[E]^j (Fin m → E)))
    (w : (hochschildChainComplex k P P).cycles j)
    (hw : (hochschildChainComplex k P P).iCycles j w =
      (koszulToHochschild k m).f j ((koszulTensorXIso k m j).inv t)) :
    koszulClass k m j t = (hochschildChainComplex k P P).homologyπ j w := by
  let z := (koszulTensor k m).moduleCatCyclesMk ((koszulTensorXIso k m j).inv t) _ rfl
    (by rw [koszulTensor_d]; simp)
  have hz : (koszulTensor k m).iCycles j z = (koszulTensorXIso k m j).inv t :=
    HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _
  have ht : ((koszulTensor k m).homologyEquivOfDEqZero rfl rfl
      (koszulTensorXIso k m j).toLinearEquiv (koszulTensor_d k m _ _) (koszulTensor_d k m _ _)).symm
        t = (koszulTensor k m).homologyπ j z := by
    rw [LinearEquiv.symm_apply_eq, HomologicalComplex.homologyEquivOfDEqZero_homologyπ, hz]
    rw [Iso.toLinearEquiv_apply, Iso.inv_hom_id_apply]
  rw [koszulClass, LinearEquiv.trans_apply, ht, Iso.toLinearEquiv_apply, asIso_hom,
    HomologicalComplex.moduleCat_homologyMap_homologyπ]
  refine congrArg _ ?_
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, hz, hw]

private theorem formsToHochschildCommHomology_koszulToForms_ιMulti (j : ℕ) (p : P)
    (i : Fin j → Fin m) :
    (hochschildCommHomologyRestrictScalarsIso k P P j).hom (formsToHochschildCommHomology k P j
        (koszulToForms k m j (BalancedTensorProduct.tmul k E p
          (exteriorPower.ιMulti E j fun q ↦ Pi.single (i q) 1)))) =
      koszulClass k m j (BalancedTensorProduct.tmul k E p
        (exteriorPower.ιMulti E j fun q ↦ Pi.single (i q) 1)) := by
  obtain ⟨w, hw⟩ := exists_iCycles_hochschildChainComplex_eq
    (hochschildCommAntisymmetrizedCycle k p fun q ↦ (X (i q) : P))
  rw [koszulToForms_tmul_ιMulti, formsToHochschildCommHomology_smul_ιMulti,
    hochschildCommHomologyRestrictScalarsIso_hom_homologyπ _ w hw]
  refine (koszulClass_apply k m _ w ?_).symm
  rw [koszulToHochschild_f_apply, hw, iCycles_hochschildCommAntisymmetrizedCycle]

/-- The class map is the antisymmetrization map composed with the projection onto forms. -/
private theorem formsToHochschildCommHomology_koszulToForms (j : ℕ)
    (t : BalancedTensorProduct k E P (⋀[E]^j (Fin m → E))) :
    (hochschildCommHomologyRestrictScalarsIso k P P j).hom
      (formsToHochschildCommHomology k P j (koszulToForms k m j t)) = koszulClass k m j t := by
  induction t using BalancedTensorProduct.induction_on with
  | ha a b ha hb =>
    simp only [map_add, hochschildCommHomologyRestrictScalarsIso_hom_add, ha, hb]
  | ht p w =>
    -- `⋀ʲ (Pᵉ)ᵐ` is spanned by wedges of basis vectors, and scalars move to the factor `P`.
    have hw : w ∈ Submodule.span E (Set.range (exteriorPower.ιMulti_family E j
        (Pi.basisFun E (Fin m)))) :=
      exteriorPower.ιMulti_family_span_of_span E (Pi.basisFun E (Fin m)).span_eq ▸
        Submodule.mem_top
    induction hw using Submodule.span_induction generalizing p with
    | mem w hw =>
      obtain ⟨s, rfl⟩ := hw
      simp only [exteriorPower.ιMulti_family, comp_def, Pi.basisFun_apply]
      exact formsToHochschildCommHomology_koszulToForms_ιMulti k m j p _
    | zero =>
      rw [BalancedTensorProduct.tmul_zero, map_zero, map_zero, map_zero,
        hochschildCommHomologyRestrictScalarsIso_hom_zero]
    | add v w _ _ hv hw =>
      simp only [BalancedTensorProduct.tmul_add, map_add,
        hochschildCommHomologyRestrictScalarsIso_hom_add, hv, hw]
    | smul e w _ hw => rw [← BalancedTensorProduct.balance, hw]

/-- **The Hochschild–Kostant–Rosenberg theorem for polynomial algebras**: over every commutative
ring `k`, the antisymmetrization map `εⱼ : Ωʲ → HHⱼ(P, P)` of `P = k[X₁, …, Xₘ]` is bijective in
every degree. -/
theorem formsToHochschildCommHomology_mvPolynomial_bijective (j : ℕ) :
    Bijective (formsToHochschildCommHomology k P j) := by
  have hiso : Bijective (hochschildCommHomologyRestrictScalarsIso k P P j).hom :=
    ConcreteCategory.bijective_of_isIso _
  have hcl : Bijective ((hochschildCommHomologyRestrictScalarsIso k P P j).hom ∘
      formsToHochschildCommHomology k P j ∘ koszulToForms k m j) := by
    convert (koszulClass k m j).bijective
    exact funext (formsToHochschildCommHomology_koszulToForms k m j)
  have h := (Bijective.of_comp_iff' hiso _).1 hcl
  -- The surjection onto forms is injective since its composite with `εⱼ` is.
  exact (Bijective.of_comp_iff _ ⟨h.injective.of_comp, koszulToForms_surjective k m j⟩).1 h

end TauCeti
