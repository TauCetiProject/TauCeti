/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.RingTheory.Valuation.LocalizationAtCenter

/-!
# Residues at a height-one prime from the residues of the ring

Let `B` be a Dedekind domain with fraction field `L` and `u` a height-one prime of `B`, with
valuation ring `O ⊆ L` and residue field `ℓ`. The ring `O` is the localization of `B` at `u`
(`IsDedekindDomain.HeightOneSpectrum.isLocalization_valuationSubring`), so every element of `O` is
a quotient `b / s` with `b, s ∈ B` and `s ∉ u`, and every residue is the quotient of two residues
of elements of `B`. In particular reduction identifies `ℓ` with `B ⧸ u`.

A map on residues is determined by its values on `B`: if a ring endomorphism `τ` of `L` preserves
`B` and satisfies `ψ (res (τ b)) = σ (ψ (res b))` for a ring map `ψ` from `ℓ` to a nontrivial
ring `Ω` and a ring endomorphism `σ` of `Ω`, then `τ` preserves `O` and satisfies the same
identity on `O`. For an automorphism `τ` of `L` over the fraction field of a subring of `B`, this
is how an automorphism of a geometric point of `B` becomes an action on residues.

If `B` is integral over `A` and the residues of `A` are the images of a ring map `π : A → k`,
then `ℓ` is algebraic over `k`. When `π` is surjective and `u` contains the image of its kernel,
the residue map of `A` factors through `π`.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.quotientEquivResidueField`: the isomorphism of `B ⧸ u` with
  the residue field at `u`.
* `IsDedekindDomain.HeightOneSpectrum.residueFieldValuationEquivAdicCompletion`: the isomorphism of
  the residue field at `u` with the residue field of the completion `L_u`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.residueFieldValuationEquivAdicCompletion_residue`: this
  isomorphism is induced by `L → L_u`.
* `IsDedekindDomain.HeightOneSpectrum.residue_algebraMap_ne_zero`: an element of `B` outside `u`
  has nonzero residue.
* `IsDedekindDomain.HeightOneSpectrum.exists_valuation_le_one_and_residue_eq`: compatibility of
  `τ` with maps on the residues of `B` extends to `O`.
* `IsDedekindDomain.HeightOneSpectrum.exists_residue_eq_of_comp_eq`: an equation `f ∘ g = σ ∘ f`
  for a group element `g` acting on `B` and `L` and the residue map `f` gives that compatibility.
* `IsDedekindDomain.HeightOneSpectrum.isAlgebraic_residueField_valuationSubring`: if `B` is integral
  over `A` and residues of `A` are given by a map `π : A → k`, the residue field is algebraic over
  `k`.
* `IsDedekindDomain.HeightOneSpectrum.exists_residue_algebraMap_eq`: if `u` contains the image of
  the kernel of a surjective ring map `π : A → k`, the residue map of `A` factors through `π`.
-/

public section

open IsLocalRing ValuativeRel

namespace IsDedekindDomain.HeightOneSpectrum

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L] (u : HeightOneSpectrum B)

variable (L) in
/-- **The residue field at `u` is `B ⧸ u`**: the isomorphism of `B ⧸ u` with the residue field of
the valuation ring of `L` at `u` that is induced by the inclusion of `B` in that ring
(`IsDedekindDomain.HeightOneSpectrum.quotientEquivResidueField_mk`). -/
noncomputable def quotientEquivResidueField :
    (B ⧸ u.asIdeal) ≃+* ResidueField (u.valuation L).valuationSubring :=
  haveI := u.isMaximal
  (RingEquiv.ofBijective _ u.asIdeal.bijective_algebraMap_quotient_residueField).trans
    u.isCenteredAt_valuationSubring.residueFieldEquiv

/-- The isomorphism of `B ⧸ u` with the residue field at `u` sends the class of `b` to the residue
of `b`. -/
@[simp]
theorem quotientEquivResidueField_mk (b : B) :
    u.quotientEquivResidueField L (Ideal.Quotient.mk u.asIdeal b) =
      residue (u.valuation L).valuationSubring ⟨algebraMap B L b, u.valuation_le_one b⟩ := by
  rw [quotientEquivResidueField, RingEquiv.trans_apply, RingEquiv.ofBijective_apply,
    Ideal.algebraMap_quotient_residueField_mk,
    ValuationSubring.IsCenteredAt.residueFieldEquiv_apply,
    ValuationSubring.IsCenteredAt.residueFieldMap_algebraMap]

variable (L) in
/-- **Completion does not change the residue field at `u`**: the isomorphism of the residue field of
the valuation ring of `L` at `u` with the residue field of the completion `L_u` that is induced by
`L → L_u` (`IsDedekindDomain.HeightOneSpectrum.residueFieldValuationEquivAdicCompletion_residue`).
Both are `B ⧸ u`. -/
noncomputable def residueFieldValuationEquivAdicCompletion :
    ResidueField (u.valuation L).valuationSubring ≃+* 𝓀[u.adicCompletion L] :=
  (u.quotientEquivResidueField L).symm.trans u.residueFieldEquivAdicCompletion

/-- The image in `L_u` of an element of the valuation ring of `L` at `u` is integral. -/
theorem algebraMap_mem_integer_adicCompletion_of_mem {x : L}
    (hx : x ∈ (u.valuation L).valuationSubring) :
    algebraMap L (u.adicCompletion L) x ∈ 𝒪[u.adicCompletion L] := by
  rw [integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring,
    algebraMap_mem_adicCompletionIntegers_iff]
  exact hx

/-- The isomorphism of residue fields along `L → L_u` sends the residue of `x` to the residue of the
image of `x` in `L_u`. -/
@[simp]
theorem residueFieldValuationEquivAdicCompletion_residue (x : (u.valuation L).valuationSubring) :
    u.residueFieldValuationEquivAdicCompletion L (residue _ x) =
      residue 𝒪[u.adicCompletion L] ⟨algebraMap L (u.adicCompletion L) x,
        u.algebraMap_mem_integer_adicCompletion_of_mem x.property⟩ := by
  -- Every residue at `u` is the residue of an element `b` of `B`.
  obtain ⟨q, hq⟩ := (u.quotientEquivResidueField L).surjective (residue _ x)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [residueFieldValuationEquivAdicCompletion, RingEquiv.trans_apply, ← hq,
    RingEquiv.symm_apply_apply, residueFieldEquivAdicCompletion_apply_mk]
  rw [quotientEquivResidueField_mk, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff] at hq
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← pow_one (maximalIdeal _),
    mem_maximalIdeal_integer_pow_iff]
  have h : Valued.v (algebraMap L (u.adicCompletion L) (algebraMap B L b - x)) < 1 := by
    rw [valuedAdicCompletion_algebraMap]
    exact hq
  rw [map_sub, ← IsScalarTower.algebraMap_apply B L (u.adicCompletion L)] at h
  exact TauCeti.lt_one_iff_le_exp_neg_one.1 h

variable [Algebra B (u.valuation L).valuationSubring]
  [IsScalarTower B (u.valuation L).valuationSubring L]

/-- An element of `B` outside `u` has nonzero residue at `u`. -/
theorem residue_algebraMap_ne_zero {s : B} (hs : s ∉ u.asIdeal) :
    residue (u.valuation L).valuationSubring (algebraMap B _ s) ≠ 0 := by
  rwa [Ne, residue_eq_zero_iff, u.algebraMap_mem_maximalIdeal_valuationSubring_iff]

/-- **Compatibility on `B` extends to residues at `u`.** Let `ψ` map the residue field at `u` to a
nontrivial ring `Ω`, let `σ` be a ring endomorphism of `Ω`, and let `τ` be a ring endomorphism of
`L` preserving `B` with `ψ (res (τ b)) = σ (ψ (res b))` for `b ∈ B`. Then `τ` preserves the
valuation ring at `u` and satisfies the same identity there. This is
`ValuationSubring.IsCenteredAt.exists_residue_eq_of_forall_algebraMap` for the valuation ring at
`u`. -/
theorem exists_valuation_le_one_and_residue_eq {Ω Fψ Fσ Fτ : Type*} [Ring Ω] [Nontrivial Ω]
    [FunLike Fψ (ResidueField (u.valuation L).valuationSubring) Ω]
    [RingHomClass Fψ (ResidueField (u.valuation L).valuationSubring) Ω] [FunLike Fσ Ω Ω]
    [RingHomClass Fσ Ω Ω] [FunLike Fτ L L] [RingHomClass Fτ L L] (ψ : Fψ) {σ : Fσ} {τ : Fτ}
    (hτ : ∀ b : B, ∃ b' : B, τ (algebraMap B L b) = algebraMap B L b' ∧
      ψ (residue (u.valuation L).valuationSubring (algebraMap B _ b')) =
        σ (ψ (residue (u.valuation L).valuationSubring (algebraMap B _ b))))
    (x : L) (hx : u.valuation L x ≤ 1) :
    ∃ hτx : u.valuation L (τ x) ≤ 1,
      ψ (residue _ ⟨τ x, ((u.valuation L).mem_valuationSubring_iff _).mpr hτx⟩) =
        σ (ψ (residue _ ⟨x, ((u.valuation L).mem_valuationSubring_iff x).mpr hx⟩)) := by
  have hc := u.isCenteredAt_valuationSubring (K := L)
  have hB (b : B) : (⟨_, hc.algebraMap_mem b⟩ : (u.valuation L).valuationSubring) =
      algebraMap B _ b :=
    Subtype.ext (IsScalarTower.algebraMap_apply B (u.valuation L).valuationSubring L b)
  -- membership in the valuation ring of `u` is by definition `u.valuation L x ≤ 1`
  refine hc.exists_residue_eq_of_forall_algebraMap (ψ₁ := (ψ : _ →+* Ω))
    (ψ₂ := (σ : Ω →+* Ω).comp (ψ : _ →+* Ω)) (τ := (τ : L →+* L)) (fun b ↦ ?_) hx
  obtain ⟨b', hb', hψb⟩ := hτ b
  have hτb : (τ : L →+* L) (algebraMap B L b) = algebraMap B L b' := by
    rw [RingHom.coe_coe, hb']
  simp only [hτb, hB, RingHom.comp_apply, RingHom.coe_coe]
  exact ⟨hc.algebraMap_mem b', hψb⟩

omit [IsScalarTower B (u.valuation L).valuationSubring L] in
/-- **A geometric-point equation gives the residue condition.** Let a monoid `G` act on `B` and `L`
compatibly with `B → L`. If `g ∈ G` and a ring endomorphism `σ` of `Ω` satisfy `f ∘ g = σ ∘ f`,
where `f : B → Ω` is the residue map at `u` followed by `ψ`, then `g` satisfies the hypothesis of
`IsDedekindDomain.HeightOneSpectrum.exists_valuation_le_one_and_residue_eq` at each `b ∈ B`, with
witness `g • b`. -/
theorem exists_residue_eq_of_comp_eq {G Ω : Type*} [Monoid G] [MulSemiringAction G B]
    [MulSemiringAction G L] [SMulDistribClass G B L] [Semiring Ω]
    (ψ : ResidueField (u.valuation L).valuationSubring →+* Ω) {g : G} {σ : Ω →+* Ω}
    (h : (ψ.comp ((residue _).comp (algebraMap B (u.valuation L).valuationSubring))).comp
        (MulSemiringAction.toRingHom G B g) =
      σ.comp (ψ.comp ((residue _).comp (algebraMap B (u.valuation L).valuationSubring))))
    (b : B) :
    ∃ b' : B, g • algebraMap B L b = algebraMap B L b' ∧
      ψ (residue _ (algebraMap B (u.valuation L).valuationSubring b')) =
        σ (ψ (residue _ (algebraMap B (u.valuation L).valuationSubring b))) :=
  ⟨g • b, (algebraMap.smul' g b L).symm, RingHom.congr_fun h b⟩

section Algebraic

variable {k A : Type*} [Field k] [CommRing A] [Algebra A B]
  [Algebra A (u.valuation L).valuationSubring] [IsScalarTower A B (u.valuation L).valuationSubring]
  [Algebra k (ResidueField (u.valuation L).valuationSubring)] {π : A →+* k}

/-- **A residue field reducing `A` through a map to `k` is algebraic over `k`.** If `B` is
integral over `A` and the residue at `u` of each `a ∈ A` is the image of `π a` for a ring map
`π : A → k`, the residue field at `u` is algebraic over `k`: the residue of `b ∈ B` is a root of the
image under `π` of a monic equation of `b` over `A`, and every residue is a quotient of two such
residues. -/
theorem isAlgebraic_residueField_valuationSubring [Algebra.IsIntegral A B]
    (hres : ∀ a, residue (u.valuation L).valuationSubring (algebraMap A _ a) =
      algebraMap k (ResidueField (u.valuation L).valuationSubring) (π a)) :
    Algebra.IsAlgebraic k (ResidueField (u.valuation L).valuationSubring) := by
  have := u.isLocalization_valuationSubring (K := L)
  have hint (b : B) : IsIntegral k (residue _ (algebraMap B (u.valuation L).valuationSubring b)) :=
    (Algebra.IsIntegral.isIntegral (R := A) b).map_of_comp_eq π
      ((residue _).comp (algebraMap B _)) <| RingHom.ext fun a ↦ by
        simp [← IsScalarTower.algebraMap_apply, hres]
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := residue_surjective z
  obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj u.asIdeal.primeCompl x
  rw [show residue _ x = residue _ (algebraMap B _ b) * (residue _ (algebraMap B _ s))⁻¹ by
    rw [← hbs, map_mul, mul_inv_cancel_right₀ (u.residue_algebraMap_ne_zero s.property)]]
  exact (hint b).isAlgebraic.mul (hint s).isAlgebraic.inv

end Algebraic

section Surjective

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra A B]
  [Algebra A (u.valuation L).valuationSubring] [IsScalarTower A B (u.valuation L).valuationSubring]
  {π : A →+* k}

/-- **The residues of `A` above `ker π` factor through `π`.** If `π : A → k` is surjective and `u`
contains the image of its kernel, the residue map of `A` at `u` is `φ ∘ π` for a ring map `φ` from
`k` to the residue field at `u`. -/
theorem exists_residue_algebraMap_eq (hπ : Function.Surjective π)
    (hu : RingHom.ker π ≤ u.asIdeal.under A) :
    ∃ φ : k →+* ResidueField (u.valuation L).valuationSubring,
      ∀ a, residue (u.valuation L).valuationSubring (algebraMap A _ a) = φ (π a) := by
  refine ⟨π.liftOfSurjective hπ ⟨(residue _).comp (algebraMap A _), fun a ha ↦ ?_⟩, fun a ↦ ?_⟩
  · have ha := hu ha
    rw [Ideal.under_def, Ideal.mem_comap] at ha
    rw [RingHom.mem_ker, RingHom.comp_apply, residue_eq_zero_iff,
      IsScalarTower.algebraMap_apply A B, u.algebraMap_mem_maximalIdeal_valuationSubring_iff]
    exact ha
  · rw [RingHom.liftOfSurjective_comp_apply, RingHom.comp_apply]

end Surjective

end IsDedekindDomain.HeightOneSpectrum
