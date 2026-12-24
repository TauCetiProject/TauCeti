/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.AlmostDescent.TensorExact
public import TauCeti.RingTheory.Perfect.BlowupCharts
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Tensor.Push.Maximal
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.Perfect.ValuationRing

/-!
# Detecting almost cohomology classes on perfect valuation rings

Let `S` be an algebra with `p = 0` over a local ring `V` with maximal ideal `𝔪`, and `N` a
`V`-module. `TauCeti.perfectAlmostCoeff N` is the coefficient functor
`D ↦ D ⊗_V (N ⊗_V 𝔪)` on perfect `S`-algebras. This file proves that a nonzero class with these
coefficients, in the lowest degree where `Ext` does not vanish, survives along a map to a
perfect algebra that is a valuation ring, when `𝔪` is not finitely generated and lies in the
radical of every nonzero principal ideal. The proof takes a maximal divisibility relation
preserving the class, uses the perfected charts of `f V = g U` to show that divisibility in the
image is total, and checks that the allowed quotients do not kill the class.

* `TauCeti.perfectAlmostCoeff`: almost coefficients on perfect algebras.
* `TauCeti.tensorPush_quotient_ne_zero_of_almost`: for an element `t₀` killing `N`, a class
  survives in the quotient by an ideal all of whose elements are divisible by the image of `t₀`,
  or by any ideal when the image of `t₀` is radical.
* `TauCeti.exists_tensorPush_ne_zero_and_dvd_total`: the class survives along a map whose image
  is totally ordered by divisibility.
* `TauCeti.exists_tensorPush_ne_zero_valuation`: the class survives in a perfect valuation ring.

## Provenance

Adapted from `New.Variety.tensorPush_quotient_ne_zero` and
`New.Variety.exists_tensorPush_ne_zero_and_dvd_total` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u t

open CategoryTheory CategoryTheory.Functor CategoryTheory.Abelian CategoryTheory.Limits
open TensorProduct IsLocalRing

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {V S : Type u} [CommRing V] [CommRing S] [Algebra V S]

local notation "coeffAlgebra" T => Algebra.compHom T (algebraMap V S)

section Local

variable [IsLocalRing V]

/-- Almost coefficients on perfect algebras, with values in modules over the algebra base. -/
@[expose] noncomputable def perfectAlmostCoeff (N : ModuleCat.{u} V) :
    PerfectAlgCat p S ⥤ ModuleCat.{u} S where
  obj D :=
    letI : Algebra V D.obj := coeffAlgebra (D.obj)
    letI : IsScalarTower V S D.obj := IsScalarTower.of_algebraMap_eq' rfl
    ModuleCat.of S (D.obj ⊗[V] (N ⊗[V] maximalIdeal V))
  map {D E} f :=
    letI : Algebra V D.obj := coeffAlgebra (D.obj)
    letI : Algebra V E.obj := coeffAlgebra (E.obj)
    letI : IsScalarTower V S D.obj := IsScalarTower.of_algebraMap_eq' rfl
    letI : IsScalarTower V S E.obj := IsScalarTower.of_algebraMap_eq' rfl
    ModuleCat.ofHom (AlgebraTensorModule.rTensor V (N ⊗[V] maximalIdeal V)
      f.hom.hom.toLinearMap)
  map_id D := by
    let _ : Algebra V D.obj := coeffAlgebra (D.obj)
    let _ : IsScalarTower V S D.obj := IsScalarTower.of_algebraMap_eq' rfl
    apply ModuleCat.hom_ext
    apply AlgebraTensorModule.ext (R := V)
    intro x y
    rfl
  map_comp {D _ F} _ _ := by
    let _ : Algebra V D.obj := coeffAlgebra (D.obj)
    let _ : Algebra V F.obj := coeffAlgebra (F.obj)
    let _ : IsScalarTower V S D.obj := IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsScalarTower V S F.obj := IsScalarTower.of_algebraMap_eq' rfl
    apply ModuleCat.hom_ext
    apply AlgebraTensorModule.ext (R := V)
    intro x y
    rfl

variable [HasExt.{t} (PerfectAlgCat p S ⥤ AddCommGrpCat.{u})]
  (N : ModuleCat.{u} V) (K : PerfectAlgCat p S ⥤ AddCommGrpCat.{u})
  {n : ℕ} {A : PerfectAlgCat p S}

local notation "Φ" => perfectAlmostCoeff (p := p) (S := S) N
local notation "J" => maximalIdeal V

omit [Fact p.Prime] in
/-- A class with almost coefficients survives in a quotient by an ideal divisible by the
annihilator, or when the image of the annihilator is radical. -/
theorem tensorPush_quotient_ne_zero_of_almost {t₀ : V} (hJ : IsIdempotentElem J)
    (hrad : J ≤ (Ideal.span {t₀}).radical) (hN : ∀ x : N, t₀ • x = 0)
    {z : Ext.{t} K (tensorCoeff Φ A.obj) n} (hz : z ≠ 0) (I : Ideal A.obj)
    (hI : let a := algebraMap S A.obj (algebraMap V S t₀)
      (∀ x ∈ I, a ∣ x) ∨ IsRadical a) :
    tensorPush K Φ n (Ideal.Quotient.mkₐ S I).toLinearMap z ≠ 0 := by
  apply (map_ne_zero_iff _ (tensorPush_bijective_of_bijective K Φ n _ ?_).injective).2 hz
  intro D
  let _ : Algebra V A.obj := coeffAlgebra (A.obj)
  let _ : Algebra V D.obj := coeffAlgebra (D.obj)
  let _ : IsScalarTower V S A.obj := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsScalarTower V S D.obj := IsScalarTower.of_algebraMap_eq' rfl
  exact Ideal.rTensor_mkQ_bijective_of_isIdempotentElem I J hJ hrad hN hI

end Local

variable [IsDomain V] [ValuationRing V] [PerfectRing S p]
  [HasExt.{t} (PerfectAlgCat p S ⥤ AddCommGrpCat.{u})]
  (N : ModuleCat.{u} V) (K : PerfectAlgCat p S ⥤ AddCommGrpCat.{u})
  {n : ℕ} {A : PerfectAlgCat p S}

local notation "Φ" => perfectAlmostCoeff (p := p) (S := S) N
local notation "J" => maximalIdeal V

private theorem injective_tensorPush_blowup_charts (hp : (p : S) = 0)
    (hfg : ¬ (J).FG) (hrad : ∀ t₀ : V, t₀ ≠ 0 → J ≤ (Ideal.span {t₀}).radical)
    {B B₁ B₂ B₀ : PerfectAlgCat p S} {f : B.obj →ₗ[S] B₁.obj × B₂.obj}
    {g : B₁.obj × B₂.obj →ₗ[S] B₀.obj} (he : Function.Exact f g)
    (hg : Function.Surjective g)
    (hf : ∀ D : PerfectAlgCat p S, Function.Injective (f.rTensor D.obj))
    (hbelow : ∀ m < n, Subsingleton (Ext.{t} K (tensorCoeff Φ B₀.obj) m)) :
    Function.Injective (tensorPush K Φ n f) := by
  refine tensorPush_injective_of_exact K Φ he hg (fun D ↦ ?_) (fun m hm ↦ hbelow m (by omega))
  let _ : Algebra V B₀.obj := coeffAlgebra (B₀.obj)
  let _ : Algebra V D.obj := coeffAlgebra (D.obj)
  let _ : IsScalarTower V S B₀.obj := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsScalarTower V S D.obj := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Module V B.obj := Module.compHom B.obj (algebraMap V S)
  let _ : Module V (B₁.obj × B₂.obj) := Module.compHom (B₁.obj × B₂.obj) (algebraMap V S)
  let _ : IsScalarTower V S B.obj := IsScalarTower.of_compHom V S B.obj
  let _ : IsScalarTower V S (B₁.obj × B₂.obj) := IsScalarTower.of_compHom V S _
  have := perfectRing_tensor hp B₀ D
  have hpT : (p : B₀.obj ⊗[S] D.obj) = 0 := by
    rw [← map_natCast (algebraMap S (B₀.obj ⊗[S] D.obj)), hp, map_zero]
  have := TauCeti.isReduced_of_perfectRing_of_natCast_eq_zero hpT
  exact rTensor_injective_of_exact_of_almost (N := N) hfg hrad he hg (hf D)

/-- If lower-degree groups vanish, a nonzero class with almost coefficients remains nonzero
along some map which makes divisibility of images total. -/
theorem exists_tensorPush_ne_zero_and_dvd_total (hp : (p : S) = 0)
    (hfg : ¬ (J).FG) (hrad : ∀ t₀ : V, t₀ ≠ 0 → J ≤ (Ideal.span {t₀}).radical)
    (hK : HasFlatBaseChange.{t} K)
    (hbelow : ∀ m < n, ∀ E : PerfectAlgCat p S, Subsingleton (Ext.{t} K (tensorCoeff Φ E.obj) m))
    {z : Ext.{t} K (tensorCoeff Φ A.obj) n} (hz : z ≠ 0) :
    ∃ (D : PerfectAlgCat p S) (ψ : A.obj →ₐ[S] D.obj),
      tensorPush K Φ n ψ.toLinearMap z ≠ 0 ∧ ∀ f g, ψ f ∣ ψ g ∨ ψ g ∣ ψ f := by
  obtain ⟨_, ⟨B, hB, hBA, hBp, ψ, hψ, rfl⟩, hmax⟩ :=
    exists_maximal_tensorPush_ne_zero K Φ n p hK hz
  let _ : CommRing B := hB
  let _ : Algebra S B := hBA
  have : PerfectRing B p := hBp
  let B' : PerfectAlgCat p S := ⟨CommAlgCat.of S B, hBp⟩
  have hmax' {E : PerfectAlgCat p S} (i : (B').obj →ₐ[S] E.obj) {f g : A.obj}
      (hi : tensorPush K Φ n (i.comp ψ).toLinearMap z ≠ 0) :
      i (ψ f) ∣ i (ψ g) → ψ f ∣ ψ g :=
    hmax ⟨E.obj, inferInstance, inferInstance, E.property, i.comp ψ, hi, rfl⟩
      (fun _ _ ↦ map_dvd i) f g
  refine ⟨B', ψ, hψ, fun f g ↦ ?_⟩
  obtain ⟨B₁, B₂, B₀, i₁, i₂, j, h₁, h₂, hj, he, hi⟩ :=
    exists_perfect_blowup_charts hp B' (ψ f) (ψ g)
  let i : (B').obj →ₗ[S] B₁.obj × B₂.obj := (i₁.prod i₂).toLinearMap
  have hpush := injective_tensorPush_blowup_charts N K hp hfg hrad he hj hi
    (fun m hm ↦ hbelow m hm B₀)
  by_contra! hh
  have hz₁ : tensorPush K Φ n (i₁.comp ψ).toLinearMap z = 0 := by
    by_contra hz₁
    exact hh.2 (hmax' i₁ hz₁ h₁)
  have hz₂ : tensorPush K Φ n (i₂.comp ψ).toLinearMap z = 0 := by
    by_contra hz₂
    exact hh.1 (hmax' i₂ hz₂ h₂)
  have hsplit : i ∘ₗ ψ.toLinearMap =
      LinearMap.inl S B₁.obj B₂.obj ∘ₗ (i₁.comp ψ).toLinearMap +
      LinearMap.inr S B₁.obj B₂.obj ∘ₗ (i₂.comp ψ).toLinearMap := by
    apply LinearMap.ext
    intro x
    change (i₁ (ψ x), i₂ (ψ x)) = (i₁ (ψ x), 0) + (0, i₂ (ψ x))
    simp
  apply hψ (hpush ?_)
  change tensorPush K Φ n i (tensorPush K Φ n ψ.toLinearMap z) = tensorPush K Φ n i 0
  rw [_root_.map_zero, ← tensorPush_comp, hsplit]
  simp [hz₁, hz₂, -AlgHom.comp_toLinearMap]

omit [Fact p.Prime] [PerfectRing S p] [HasExt.{t} (PerfectAlgCat p S ⥤ AddCommGrpCat.{u})] in
/-- A class tensored with a zero ring vanishes. -/
private theorem isZero_tensorCoeff_of_subsingleton (E : PerfectAlgCat p S) [Subsingleton E.obj] :
    IsZero (tensorCoeff Φ E.obj) := by
  apply IsZero.of_epi_eq_zero (𝟙 _)
  apply NatTrans.ext
  funext D
  apply ConcreteCategory.hom_ext
  intro x
  change (_ : E.obj ⊗[S] ((perfectAlmostCoeff (p := p) (S := S) N).obj D)) = _
  exact Subsingleton.elim _ _

/-- A nonzero almost-cohomology class survives in a perfect valuation algebra. -/
theorem exists_tensorPush_ne_zero_valuation (hp : (p : S) = 0)
    (hfg : ¬ (J).FG) (hrad : ∀ t₀ : V, t₀ ≠ 0 → J ≤ (Ideal.span {t₀}).radical)
    (hK : HasFlatBaseChange.{t} K)
    (hbelow : ∀ m < n, ∀ E : PerfectAlgCat p S, Subsingleton (Ext.{t} K (tensorCoeff Φ E.obj) m))
    {z : Ext.{t} K (tensorCoeff Φ A.obj) n} (hz : z ≠ 0) :
    ∃ (W : PerfectAlgCat p S) (_ : IsDomain W.obj) (_ : ValuationRing W.obj)
      (α : A.obj →ₐ[S] W.obj), tensorPush K Φ n α.toLinearMap z ≠ 0 := by
  obtain ⟨B, ψ, hψ, htotal⟩ := exists_tensorPush_ne_zero_and_dvd_total N K hp hfg hrad hK hbelow hz
  obtain ⟨E, k, hk, hktotal⟩ := exists_tensorPush_ne_zero_and_dvd_total N K hp hfg hrad hK hbelow hψ
  have : Nontrivial E.obj := by
    rcases subsingleton_or_nontrivial E.obj with _ | hE
    · have := subsingleton_ext_of_isZero_right K (isZero_tensorCoeff_of_subsingleton N E) n
      exact (hk (Subsingleton.elim _ _)).elim
    · exact hE
  have : Nontrivial B.obj := k.toRingHom.domain_nontrivial
  have hpB : (p : B.obj) = 0 := by rw [← map_natCast (algebraMap S B.obj), hp, map_zero]
  have : CharP B.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hpB
  have hpE : (p : E.obj) = 0 := by rw [← map_natCast (algebraMap S E.obj), hp, map_zero]
  have : IsReduced E.obj := TauCeti.isReduced_of_perfectRing_of_natCast_eq_zero hpE
  obtain ⟨W, hW, hWS, hWd, hWv, hWp, α, β, hβα, _⟩ :=
    ψ.exists_perfect_valuationRing_factor p k htotal hktotal
  refine ⟨⟨CommAlgCat.of S W, hWp⟩, hWd, hWv, α, fun ha ↦ hk ?_⟩
  rw [← tensorPush_comp, ← AlgHom.comp_toLinearMap, ← hβα, AlgHom.comp_toLinearMap,
    tensorPush_comp, ha, map_zero]


end TauCeti
