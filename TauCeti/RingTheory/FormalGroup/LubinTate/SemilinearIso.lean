/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LubinTate.FormalModule
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Lubin–Tate modules of different uniformizers

Let `O` be a discrete valuation ring with finite residue field of cardinality `q`, let `π` and
`ϖ = v π` be two uniformizers, with `v` a unit, and let `f` and `g` be Lubin–Tate series for `π` and
`ϖ`. The formal `O`-modules `F_f` and `F_g` need not be isomorphic over `O`. This file proves that
they become isomorphic over every complete discrete valuation ring `A` over `O` in which `π` is
still a uniformizer and which has

* an `O`-algebra endomorphism `φ` lifting the `q`-power Frobenius of the residue field of `A`, and
* a unit `w` with `φ(w) = v w`.

Both exist when `A` is the ring of integers of the completed maximal unramified extension.

The isomorphism is the series `θ ∈ A⟦X⟧` with linear coefficient `w` and `g(θ) = θ^φ(f)`, where
`θ^φ` is `θ` with `φ` applied to its coefficients. It exists and is unique by semilinear Lubin–Tate
interpolation. By the same uniqueness it is a homomorphism of formal `O`-modules, and
`θ^φ = θ ∘ [v]_f`. The last equation measures the failure of `θ` to be defined over the ring of
`φ`-invariants.

## Main results

* `TauCeti.IsLubinTateSeries.exists_formalGroupIso_map_eq_subst_act`: the isomorphism of formal
  `O`-modules `θ : F_f ≅ F_g` over `A`, with `θ^φ = θ ∘ [v]_f`.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387, §2, Lemma 2.
* J.-P. Serre, *Local class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Academic Press (1967), §3.7, Lemma 9.
-/

public section

noncomputable section

namespace TauCeti

open IsLocalRing

section BaseChange

variable {O A : Type*} [CommRing O] [CommRing A] [Algebra O A]

/-- An `O`-algebra endomorphism fixes the coefficients of a series defined over `O`. -/
private theorem map_map_algebraMap (φ : A →ₐ[O] A) (h : PowerSeries O) :
    (h.map (algebraMap O A)).map (φ : A →+* A) = h.map (algebraMap O A) := by
  ext n
  simp

variable [IsDomain O] [IsDiscreteValuationRing O] {π : O} {f : PowerSeries O} (φ : A →ₐ[O] A)

/-- The base change to `A` of the Lubin–Tate group law of `f` solves the semilinear interpolation
problem for `f` and `f` with linear form `X + Y`. -/
private theorem isSemilinearLubinTateInterpolant_map_formalGroup
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f) (hπ : Irreducible π) :
    IsSemilinearLubinTateInterpolant (φ : A →+* A) (f.map (algebraMap O A))
      (f.map (algebraMap O A)) (fun _ ↦ 1)
      ((hf.formalGroup hπ).map (algebraMap O A)).toPowerSeries := by
  have h := (((hf.formalModule hπ).act π).map (algebraMap O A)).hom
  rw [FormalGroupHom.map_toPowerSeries, hf.formalModule_act_uniformizer] at h
  refine IsLubinTateInterpolant.semilinear ⟨FormalGroup.zero_constantCoeff _,
    Fin.forall_fin_two.mpr ⟨FormalGroup.lin_coeff_X _, FormalGroup.lin_coeff_Y _⟩, h⟩ ?_
  rw [FormalGroup.map_toPowerSeries, MvPowerSeries.map_map]
  congr 2
  ext x
  simp

/-- The base change to `A` of `[a]_f` solves the semilinear interpolation problem for `f` and `f`
with linear form `a X`. -/
private theorem isSemilinearLubinTateInterpolant_map_act
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f) (hπ : Irreducible π) (a : O) :
    IsSemilinearLubinTateInterpolant (φ : A →+* A) (f.map (algebraMap O A))
      (f.map (algebraMap O A)) (fun _ : Unit ↦ algebraMap O A a)
      (((hf.formalModule hπ).act a).toPowerSeries.map (algebraMap O A)) := by
  have h₀ := (((hf.formalModule hπ).act a).map (algebraMap O A)).zero_constantCoeff
  rw [FormalGroupHom.map_toPowerSeries] at h₀
  refine IsLubinTateInterpolant.semilinear ⟨h₀, fun _ ↦ ?_, ?_⟩ (map_map_algebraMap φ _)
  · exact (PowerSeries.coeff_map _ _ _).trans
      (by rw [FormalModule.coeff_one_act, Algebra.algebraMap_self, RingHom.id_apply])
  · have h := congrArg (fun u ↦ (FormalGroupHom.map u (algebraMap O A)).toPowerSeries)
      ((hf.formalModule hπ).act_comp_act_comm π a)
    simpa [FormalGroupHom.map_comp, PowerSeries.toMvPowerSeries_unit, ← PowerSeries.subst_def]
      using h

end BaseChange

variable {O A : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra O A]
  {π ϖ : O} {f g : PowerSeries O} {φ : A →ₐ[O] A}

namespace IsLubinTateSeries

/-- The semilinear interpolation problem over `A` for `g` and `f` with linear form `∑ aᵢ w Xᵢ`,
where `aᵢ ∈ O` and `φ(w) = v w`, has a unique solution. -/
private theorem existsUnique_isSemilinearLubinTateInterpolant_map
    [IsAdicComplete (maximalIdeal A) A] (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f)
    (hg : IsLubinTateSeries ϖ (Nat.card (ResidueField O)) g) (hπ : Irreducible π)
    (hA : Irreducible (algebraMap O A π))
    (hφ : ∀ x, residue A (φ x) = residue A x ^ Nat.card (ResidueField O)) {v : Oˣ}
    (hv : ϖ = v * π) {w : A} (hw : φ w = algebraMap O A v * w) {σ : Type*} [Finite σ] (a : σ → O) :
    ∃! H : MvPowerSeries σ A, IsSemilinearLubinTateInterpolant (φ : A →+* A)
      (g.map (algebraMap O A)) (f.map (algebraMap O A)) (fun i ↦ algebraMap O A (a i) * w) H := by
  -- write `q = p ^ n`, and transfer the Lubin–Tate conditions to `A`
  have := hf.finite_residueField
  have := Fintype.ofFinite (ResidueField O)
  obtain ⟨p, _⟩ := CharP.exists (ResidueField O)
  obtain ⟨n, hp, hq⟩ := FiniteField.card (ResidueField O) p
  rw [← Nat.card_eq_fintype_card] at hq
  have : IsLocalHom (algebraMap O A) :=
    TauCeti.IsDiscreteValuationRing.isLocalHom_of_not_isUnit_map _ hπ hA.not_isUnit
  have : CharP (ResidueField A) p :=
    charP_of_injective_algebraMap (algebraMap (ResidueField O) (ResidueField A)).injective p
  have := ExpChar.prime (R := ResidueField A) hp
  have hfA := hq ▸ hf.map (algebraMap O A) rfl
  have hgA := hq ▸ hg.map (algebraMap O A) rfl
  have hϖA : Irreducible (algebraMap O A ϖ) := by
    rw [hv, map_mul, mul_comm]
    exact (irreducible_mul_isUnit (v.isUnit.map _)).mpr hA
  -- the linear form `c w X` satisfies the equation in degree one, for every `c ∈ O`
  refine hgA.existsUnique_isSemilinearLubinTateInterpolant (fun x ↦ by simpa [← hq] using hφ x) hϖA
    hfA fun i ↦ ?_
  rw [AlgHom.coe_toRingHom, map_mul, AlgHom.commutes, hw, hv, map_mul]
  ring

/-- **Lubin–Tate modules of different uniformizers are isomorphic over the completed maximal
unramified extension** (LT65, §2, Lemma 2). Let `π` and `ϖ = v π` be uniformizers of `O`, with `v`
a unit, and let `f` and `g` be Lubin–Tate series for `π` and `ϖ`. Let `A` be a complete discrete
valuation ring over `O` in which `π` is a uniformizer, `φ` an `O`-algebra endomorphism of `A`
lifting the `q`-power Frobenius of the residue field, where `q` is the residue cardinality of `O`,
and `w` a unit of `A` with `φ(w) = v w`. Then there is an isomorphism `θ : F_f ≅ F_g` of formal
`O`-modules over `A` with linear coefficient `w` such that `θ^φ = θ ∘ [v]_f`, where `θ^φ` is `θ`
with `φ` applied to its coefficients. -/
theorem exists_formalGroupIso_map_eq_subst_act [IsAdicComplete (maximalIdeal A) A]
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f)
    (hg : IsLubinTateSeries ϖ (Nat.card (ResidueField O)) g) (hπ : Irreducible π)
    (hϖ : Irreducible ϖ) (hA : Irreducible (algebraMap O A π))
    (hφ : ∀ x, residue A (φ x) = residue A x ^ Nat.card (ResidueField O)) {v : Oˣ}
    (hv : ϖ = v * π) {w : Aˣ} (hw : φ w = algebraMap O A v * w) :
    ∃ θ : FormalGroupIso ((hf.formalGroup hπ).map (algebraMap O A))
        ((hg.formalGroup hϖ).map (algebraMap O A)),
      (∀ a : O, θ.toHom.comp (((hf.formalModule hπ).act a).map (algebraMap O A)) =
          (((hg.formalModule hϖ).act a).map (algebraMap O A)).comp θ.toHom) ∧
        PowerSeries.coeff 1 θ.toHom.toPowerSeries = w ∧
        θ.toHom.toPowerSeries.map (φ : A →+* A) = θ.toHom.toPowerSeries.subst
          (((hf.formalModule hπ).act v).toPowerSeries.map (algebraMap O A)) := by
  have hf₀ : PowerSeries.constantCoeff (f.map (algebraMap O A)) = 0 := by
    rw [PowerSeries.constantCoeff_map, hf.constantCoeff_eq_zero, map_zero]
  have hg₀ : PowerSeries.constantCoeff (g.map (algebraMap O A)) = 0 := by
    rw [PowerSeries.constantCoeff_map, hg.constantCoeff_eq_zero, map_zero]
  have huniq {σ : Type} [Finite σ] {a : σ → O} {H G : MvPowerSeries σ A}
      (hH : IsSemilinearLubinTateInterpolant (φ : A →+* A) (g.map (algebraMap O A))
        (f.map (algebraMap O A)) (fun i ↦ algebraMap O A (a i) * w) H)
      (hG : IsSemilinearLubinTateInterpolant (φ : A →+* A) (g.map (algebraMap O A))
        (f.map (algebraMap O A)) (fun i ↦ algebraMap O A (a i) * w) G) : H = G :=
    (hf.existsUnique_isSemilinearLubinTateInterpolant_map hg hπ hA hφ hv hw a).unique hH hG
  obtain ⟨θ, hθ, -⟩ :=
    hf.existsUnique_isSemilinearLubinTateInterpolant_map hg hπ hA hφ hv hw fun _ : Unit ↦ 1
  have hθ₀ : PowerSeries.constantCoeff θ = 0 := hθ.constantCoeff_eq_zero
  have hθ₁ : PowerSeries.coeff 1 θ = w := by simpa using hθ.coeff_single ()
  -- `θ` is a homomorphism of formal group laws
  have hhom : PowerSeries.subst ((hf.formalGroup hπ).map (algebraMap O A)).toPowerSeries θ =
      MvPowerSeries.subst (fun i ↦ PowerSeries.toMvPowerSeries i θ)
        ((hg.formalGroup hϖ).map (algebraMap O A)).toPowerSeries := by
    have hX (i : Fin 2) := hθ.subst hf₀ hf₀ fun _ ↦
      (isLubinTateInterpolant_X hf₀ i).semilinear (MvPowerSeries.map_X (φ : A →+* A) i)
    simp only [PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.subst_def]
    refine huniq (a := fun _ ↦ 1) ?_ ?_
    · simpa using hθ.subst hf₀ hf₀ fun _ ↦
        isSemilinearLubinTateInterpolant_map_formalGroup φ hf hπ
    · simpa using (isSemilinearLubinTateInterpolant_map_formalGroup φ hg hϖ).subst hg₀ hf₀ hX
  -- `θ` commutes with the action of `O`
  have hact (a : O) : PowerSeries.subst
        (((hf.formalModule hπ).act a).toPowerSeries.map (algebraMap O A)) θ =
      PowerSeries.subst θ (((hg.formalModule hϖ).act a).toPowerSeries.map (algebraMap O A)) := by
    refine huniq (σ := Unit) (a := fun _ ↦ a) ?_ ?_
    · simpa [PowerSeries.subst_def, mul_comm] using hθ.subst hf₀ hf₀ fun _ ↦
        isSemilinearLubinTateInterpolant_map_act φ hf hπ a
    · simpa [PowerSeries.subst_def] using
        (isSemilinearLubinTateInterpolant_map_act φ hg hϖ a).subst hg₀ hf₀ fun _ ↦ hθ
  have hmap : PowerSeries.map (φ : A →+* A) θ = PowerSeries.subst
      (((hf.formalModule hπ).act v).toPowerSeries.map (algebraMap O A)) θ :=
    huniq (σ := Unit) (a := fun _ ↦ v) (H := MvPowerSeries.map (φ : A →+* A) θ)
      (by simpa [hw] using hθ.map (map_map_algebraMap φ g) (map_map_algebraMap φ f) hf₀)
      (by simpa [PowerSeries.subst_def, mul_comm] using hθ.subst hf₀ hf₀ fun _ ↦
        isSemilinearLubinTateInterpolant_map_act φ hf hπ v)
  let θ' : FormalGroupHom ((hf.formalGroup hπ).map (algebraMap O A))
      ((hg.formalGroup hϖ).map (algebraMap O A)) := ⟨θ, hθ₀, hhom⟩
  refine ⟨θ'.toIso (hθ₁ ▸ w.isUnit), fun a ↦ ?_, by rwa [FormalGroupHom.toIso_toHom], by
    rwa [FormalGroupHom.toIso_toHom]⟩
  apply FormalGroupHom.ext
  simp only [FormalGroupHom.toIso_toHom, FormalGroupHom.comp_toPowerSeries,
    FormalGroupHom.map_toPowerSeries]
  exact hact a

end IsLubinTateSeries

end TauCeti
