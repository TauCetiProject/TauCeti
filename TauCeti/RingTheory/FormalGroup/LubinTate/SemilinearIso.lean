/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LubinTate.FormalModule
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
`θ^φ = θ ∘ [v]_f`. More generally `θ^ψ = θ ∘ [c]_f` for every `O`-algebra endomorphism `ψ` of `A`
with `ψ(w) = c w` for some `c ∈ O`: both sides are homomorphisms of formal `O`-modules with linear
coefficient `c w`. This equation measures the failure of `θ` to be defined over the ring of
`ψ`-invariants.

## Main results

* `TauCeti.IsLubinTateSeries.exists_formalGroupIso_map_eq_subst_act`: the isomorphism of formal
  `O`-modules `θ : F_f ≅ F_g` over `A`, with `θ^ψ = θ ∘ [c]_f` when `ψ(w) = c w`; in particular
  `θ^φ = θ ∘ [v]_f`.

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

variable [IsDomain O] [IsDiscreteValuationRing O] {π : O} {f : PowerSeries O} (φ : A →ₐ[O] A)

/-- The base change to `A` of the Lubin–Tate group law of `f` solves the semilinear interpolation
problem for `f` and `f` with linear form `X + Y`. -/
private theorem isSemilinearLubinTateInterpolant_map_formalGroup
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f) (hπ : Irreducible π) :
    IsSemilinearLubinTateInterpolant (φ : A →+* A) (f.map (algebraMap O A))
      (f.map (algebraMap O A)) (fun _ ↦ 1)
      ((hf.formalGroup hπ).map (algebraMap O A)).toPowerSeries := by
  simpa using (isSemilinearLubinTateInterpolant_id_iff.mpr
    (hf.isLubinTateInterpolant_formalGroup hπ)).map (algebraMap O A) φ.comp_algebraMap.symm
      hf.constantCoeff_eq_zero

/-- The base change to `A` of `[a]_f` solves the semilinear interpolation problem for `f` and `f`
with linear form `a X`. -/
private theorem isSemilinearLubinTateInterpolant_map_act
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f) (hπ : Irreducible π) (a : O) :
    IsSemilinearLubinTateInterpolant (φ : A →+* A) (f.map (algebraMap O A))
      (f.map (algebraMap O A)) (fun _ : Unit ↦ algebraMap O A a)
      (((hf.formalModule hπ).act a).toPowerSeries.map (algebraMap O A)) := by
  rw [PowerSeries.map_eq_mvPowerSeries_map]
  exact (isSemilinearLubinTateInterpolant_id_iff.mpr
    (hf.isLubinTateInterpolant_formalModule_act hπ a)).map (algebraMap O A) φ.comp_algebraMap.symm
      hf.constantCoeff_eq_zero

end BaseChange

variable {O A : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra O A]
  {π ϖ : O} {f g : PowerSeries O} {φ : A →ₐ[O] A}

namespace IsLubinTateSeries

/-- The semilinear interpolation problem over `A` for `g` and `f` with linear form `∑ aᵢ w Xᵢ`,
where `aᵢ ∈ O` and `φ(w) = v w`, has a unique solution. -/
private theorem existsUnique_isSemilinearLubinTateInterpolant_map
    [IsAdicComplete (maximalIdeal A) A] (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f)
    (hg : IsLubinTateSeries ϖ (Nat.card (ResidueField O)) g) (hϖ : Irreducible ϖ)
    (hϖA : Irreducible (algebraMap O A ϖ))
    (hφ : ∀ x, residue A (φ x) = residue A x ^ Nat.card (ResidueField O)) {v : Oˣ}
    (hv : ϖ = v * π) {w : A} (hw : φ w = algebraMap O A v * w) {σ : Type*} (a : σ → O) :
    ∃! H : MvPowerSeries σ A, IsSemilinearLubinTateInterpolant (φ : A →+* A)
      (g.map (algebraMap O A)) (f.map (algebraMap O A)) (fun i ↦ algebraMap O A (a i) * w) H := by
  -- write `q = p ^ n`, and transfer the Lubin–Tate conditions to `A`
  have := hf.finite_residueField
  have := Fintype.ofFinite (ResidueField O)
  obtain ⟨p, _, n, hp, hq⟩ := FiniteField.card' (ResidueField O)
  rw [← Nat.card_eq_fintype_card] at hq
  have : IsLocalHom (algebraMap O A) :=
    TauCeti.IsDiscreteValuationRing.isLocalHom_of_not_isUnit_map _ hϖ hϖA.not_isUnit
  have : CharP (ResidueField A) p :=
    charP_of_injective_algebraMap (algebraMap (ResidueField O) (ResidueField A)).injective p
  have := ExpChar.prime (R := ResidueField A) hp
  have hfA := hq ▸ hf.map (algebraMap O A) rfl
  have hgA := hq ▸ hg.map (algebraMap O A) rfl
  -- the linear form `c w X` satisfies the equation in degree one, for every `c ∈ O`
  refine hgA.existsUnique_isSemilinearLubinTateInterpolant (fun x ↦ by simpa [← hq] using hφ x) hϖA
    hfA fun i ↦ ?_
  rw [AlgHom.coe_toRingHom, map_mul, AlgHom.commutes, hw, hv, map_mul]
  ring

omit [IsDiscreteValuationRing A] in
/-- A homomorphism `θ : F_f → F_g` of formal `O`-modules over `A` satisfies `θ^ψ = θ ∘ [c]_f` for an
`O`-algebra endomorphism `ψ` of `A` which multiplies the linear coefficient of `θ` by `c ∈ O`. -/
private theorem map_eq_subst_act_of_comp_act_eq
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f)
    (hg : IsLubinTateSeries ϖ (Nat.card (ResidueField O)) g) (hπ : Irreducible π)
    (hϖ : Irreducible ϖ) (hA : Irreducible (algebraMap O A ϖ))
    {θ : FormalGroupHom ((hf.formalGroup hπ).map (algebraMap O A))
      ((hg.formalGroup hϖ).map (algebraMap O A))}
    (hθ : ∀ a : O, θ.comp (((hf.formalModule hπ).act a).map (algebraMap O A)) =
      (((hg.formalModule hϖ).act a).map (algebraMap O A)).comp θ) {ψ : A →ₐ[O] A} {c : O}
    (hc : ψ (PowerSeries.coeff 1 θ.toPowerSeries) =
      algebraMap O A c * PowerSeries.coeff 1 θ.toPowerSeries) :
    θ.toPowerSeries.map (ψ : A →+* A) = θ.toPowerSeries.subst
      (((hf.formalModule hπ).act c).toPowerSeries.map (algebraMap O A)) := by
  -- both sides solve the linear interpolation problem `g(H) = H([ϖ]_f)`
  have hsol {H : PowerSeries A} (h₀ : PowerSeries.constantCoeff H = 0)
      (h₁ : PowerSeries.coeff 1 H = algebraMap O A c * PowerSeries.coeff 1 θ.toPowerSeries)
      (h : (g.map (algebraMap O A)).subst H =
        H.subst (((hf.formalModule hπ).act ϖ).toPowerSeries.map (algebraMap O A))) :=
    isSemilinearLubinTateInterpolant_id_iff.mp <|
      isSemilinearLubinTateInterpolant_unit_iff.mpr ⟨h₀, h₁, by simpa using h⟩
  have hϖθ := congrArg FormalGroupHom.toPowerSeries (hθ ϖ)
  simp only [FormalGroupHom.comp_toPowerSeries, FormalGroupHom.map_toPowerSeries,
    formalModule_act_uniformizer] at hϖθ
  have hP₀ := (((hf.formalModule hπ).act ϖ).map (algebraMap O A)).zero_constantCoeff
  rw [FormalGroupHom.map_toPowerSeries] at hP₀
  have h₁ := hsol (H := θ.toPowerSeries.map (ψ : A →+* A))
    (by rw [PowerSeries.constantCoeff_map, θ.zero_constantCoeff, map_zero])
    (by rw [PowerSeries.coeff_map, AlgHom.coe_toRingHom, hc]) <| by
      have h := congrArg (PowerSeries.map (ψ : A →+* A)) hϖθ
      rw [PowerSeries.map_subst' _ (.of_constantCoeff_zero' hP₀),
        PowerSeries.map_subst' _ θ.hasSubst] at h
      simpa only [PowerSeries.map_map_algebraMap] using h.symm
  have h₂ := hsol (θ.comp (((hf.formalModule hπ).act c).map (algebraMap O A))).zero_constantCoeff
    (by
      rw [FormalGroupHom.comp_toPowerSeries, PowerSeries.coeff_one_subst
        (((hf.formalModule hπ).act c).map (algebraMap O A)).zero_constantCoeff,
        FormalGroupHom.map_toPowerSeries, PowerSeries.coeff_map, FormalModule.coeff_one_act,
        Algebra.algebraMap_self_apply, Algebra.algebraMap_self_apply, mul_comm]) <| by
      have h : (((hg.formalModule hϖ).act ϖ).map (algebraMap O A)).comp
            (θ.comp (((hf.formalModule hπ).act c).map (algebraMap O A))) =
          (θ.comp (((hf.formalModule hπ).act c).map (algebraMap O A))).comp
            (((hf.formalModule hπ).act ϖ).map (algebraMap O A)) := by
        rw [← FormalGroupHom.comp_assoc, ← hθ, FormalGroupHom.comp_assoc,
          FormalGroupHom.comp_assoc, ← FormalGroupHom.map_comp, ← FormalGroupHom.map_comp,
          FormalModule.act_comp_act_comm]
      simpa only [FormalGroupHom.comp_toPowerSeries, FormalGroupHom.map_toPowerSeries,
        formalModule_act_uniformizer] using congrArg FormalGroupHom.toPowerSeries h
  rw [FormalGroupHom.comp_toPowerSeries, FormalGroupHom.map_toPowerSeries] at h₂
  -- `ϖ - ϖ ^ r = ϖ (1 - ϖ ^ (r - 1))` is a nonzero element of `A` for `r ≥ 2`
  refine eq_of_lubinTate_functional_equation (σ := Unit) (f := g.map (algebraMap O A))
    (π := algebraMap O A ϖ) (fun r hr ↦ ?_) (by rw [PowerSeries.coeff_map, hg.coeff_one]) hP₀
    (by rw [PowerSeries.coeff_map, FormalModule.coeff_one_act, Algebra.algebraMap_self_apply])
    h₁.constantCoeff_eq_zero h₂.constantCoeff_eq_zero
    (fun i ↦ (h₁.coeff_single i).trans (h₂.coeff_single i).symm)
    (by simpa only [PowerSeries.toMvPowerSeries_eq_subst] using h₁.subst_eq)
    (by simpa only [PowerSeries.toMvPowerSeries_eq_subst] using h₂.subst_eq)
  refine IsLeftCancelMulZero.mul_left_cancel_of_ne_zero fun h ↦ hA.not_isUnit ?_
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  refine IsUnit.of_mul_eq_one (algebraMap O A ϖ ^ s) (mul_left_cancel₀ hA.ne_zero ?_)
  linear_combination -h

/-- **Lubin–Tate modules of different uniformizers are isomorphic over the completed maximal
unramified extension** (LT65, §2, Lemma 2). Let `π` and `ϖ = v π` be uniformizers of `O`, with `v`
a unit, and let `f` and `g` be Lubin–Tate series for `π` and `ϖ`. Let `A` be a complete discrete
valuation ring over `O` in which `π` is a uniformizer, `φ` an `O`-algebra endomorphism of `A`
lifting the `q`-power Frobenius of the residue field, where `q` is the residue cardinality of `O`,
and `w` a unit of `A` with `φ(w) = v w`. Then there is an isomorphism `θ : F_f ≅ F_g` of formal
`O`-modules over `A` with linear coefficient `w` such that `θ^ψ = θ ∘ [c]_f` for every `O`-algebra
endomorphism `ψ` of `A` with `ψ(w) = c w`, `c ∈ O`, where `θ^ψ` is `θ` with `ψ` applied to its
coefficients. In particular `θ^φ = θ ∘ [v]_f`. -/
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
        ∀ (ψ : A →ₐ[O] A) (c : O), ψ w = algebraMap O A c * w →
          θ.toHom.toPowerSeries.map (ψ : A →+* A) = θ.toHom.toPowerSeries.subst
            (((hf.formalModule hπ).act c).toPowerSeries.map (algebraMap O A)) := by
  have hϖA : Irreducible (algebraMap O A ϖ) := by
    rw [hv, map_mul, mul_comm]
    exact (irreducible_mul_isUnit (v.isUnit.map _)).mpr hA
  have hf₀ : PowerSeries.constantCoeff (f.map (algebraMap O A)) = 0 := by
    rw [PowerSeries.constantCoeff_map, hf.constantCoeff_eq_zero, map_zero]
  have hg₀ : PowerSeries.constantCoeff (g.map (algebraMap O A)) = 0 := by
    rw [PowerSeries.constantCoeff_map, hg.constantCoeff_eq_zero, map_zero]
  have huniq {σ : Type} {a : σ → O} {H G : MvPowerSeries σ A}
      (hH : IsSemilinearLubinTateInterpolant (φ : A →+* A) (g.map (algebraMap O A))
        (f.map (algebraMap O A)) (fun i ↦ algebraMap O A (a i) * w) H)
      (hG : IsSemilinearLubinTateInterpolant (φ : A →+* A) (g.map (algebraMap O A))
        (f.map (algebraMap O A)) (fun i ↦ algebraMap O A (a i) * w) G) : H = G :=
    (hf.existsUnique_isSemilinearLubinTateInterpolant_map hg hϖ hϖA hφ hv hw a).unique hH hG
  obtain ⟨θ, hθ, -⟩ :=
    hf.existsUnique_isSemilinearLubinTateInterpolant_map hg hϖ hϖA hφ hv hw fun _ : Unit ↦ 1
  obtain ⟨hθ₀, hθ₁, -⟩ := isSemilinearLubinTateInterpolant_unit_iff.mp hθ
  rw [map_one, one_mul] at hθ₁
  -- `θ` is a homomorphism of formal group laws
  have hhom : PowerSeries.subst ((hf.formalGroup hπ).map (algebraMap O A)).toPowerSeries θ =
      MvPowerSeries.subst (fun i ↦ PowerSeries.toMvPowerSeries i θ)
        ((hg.formalGroup hϖ).map (algebraMap O A)).toPowerSeries := by
    have hX (i : Fin 2) := hθ.subst hf₀ hf₀ fun _ ↦
      (isLubinTateInterpolant_X hf₀ i).isSemilinearLubinTateInterpolant
        (MvPowerSeries.map_X (φ : A →+* A) i)
    simp only [PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.subst_def]
    refine huniq (a := fun _ ↦ 1) ?_ ?_
    · simpa using hθ.subst hf₀ hf₀ fun _ ↦
        isSemilinearLubinTateInterpolant_map_formalGroup φ hf hπ
    · simpa using (isSemilinearLubinTateInterpolant_map_formalGroup φ hg hϖ).subst hg₀ hf₀ hX
  let θ' : FormalGroupHom ((hf.formalGroup hπ).map (algebraMap O A))
      ((hg.formalGroup hϖ).map (algebraMap O A)) := ⟨θ, hθ₀, hhom⟩
  -- `θ` commutes with the action of `O`
  have hact (a : O) : θ'.comp (((hf.formalModule hπ).act a).map (algebraMap O A)) =
      (((hg.formalModule hϖ).act a).map (algebraMap O A)).comp θ' := by
    apply FormalGroupHom.ext
    simp only [FormalGroupHom.comp_toPowerSeries, FormalGroupHom.map_toPowerSeries]
    refine huniq (σ := Unit) (a := fun _ ↦ a) ?_ ?_
    · simpa [PowerSeries.subst_def, mul_comm] using hθ.subst hf₀ hf₀ fun _ ↦
        isSemilinearLubinTateInterpolant_map_act φ hf hπ a
    · simpa [PowerSeries.subst_def] using
        (isSemilinearLubinTateInterpolant_map_act φ hg hϖ a).subst hg₀ hf₀ fun _ ↦ hθ
  refine ⟨θ'.toIso (hθ₁ ▸ w.isUnit), ?_⟩
  rw [FormalGroupHom.toIso_toHom]
  exact ⟨hact, hθ₁, fun ψ c hc ↦
    hf.map_eq_subst_act_of_comp_act_eq hg hπ hϖ hϖA hact (by rwa [hθ₁])⟩

end IsLubinTateSeries

end TauCeti
