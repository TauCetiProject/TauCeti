/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
public import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral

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

The results on maps and on `A` take the algebra structure of `O` over `B` as a hypothesis, since
there is no such instance in general. The inclusion of `B` in `L` gives one, as a definition.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.valuationSubringAlgebra`: the algebra structure of `O` over
  `B` given by the inclusion of `B` in `L`.
* `IsDedekindDomain.HeightOneSpectrum.quotientEquivResidueField`: the isomorphism of `B ⧸ u` with
  the residue field at `u`.

## Main results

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

open IsLocalRing

namespace IsDedekindDomain.HeightOneSpectrum

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L] (u : HeightOneSpectrum B)

section Quotient

/-- The algebra structure of the valuation ring at `u` over `B` that is given by the inclusion of
`B` in `L`. It is not an instance: the results on residues at `u` take any algebra structure that is
compatible with `L`, and this one is
(`IsDedekindDomain.HeightOneSpectrum.isScalarTower_valuationSubring`). -/
@[implicit_reducible]
noncomputable def valuationSubringAlgebra : Algebra B (u.valuation L).valuationSubring :=
  ((algebraMap B L).codRestrict (u.valuation L).valuationSubring u.valuation_le_one).toAlgebra

attribute [local instance] valuationSubringAlgebra

/-- The algebra map of `IsDedekindDomain.HeightOneSpectrum.valuationSubringAlgebra` sends `b` to its
image in `L`, as an element of the valuation ring at `u`. -/
@[simp]
theorem algebraMap_valuationSubring (b : B) :
    algebraMap B (u.valuation L).valuationSubring b = ⟨algebraMap B L b, u.valuation_le_one b⟩ := by
  rw [RingHom.algebraMap_toAlgebra]
  exact Subtype.ext (RingHom.codRestrict_apply _ _ _ b)

/-- The algebra structure `IsDedekindDomain.HeightOneSpectrum.valuationSubringAlgebra` is compatible
with the inclusions of `B` and of the valuation ring at `u` in `L`. -/
theorem isScalarTower_valuationSubring : IsScalarTower B (u.valuation L).valuationSubring L :=
  .of_algebraMap_eq fun b ↦ by
    rw [u.algebraMap_valuationSubring, ValuationSubring.algebraMap_apply]

attribute [local instance] isScalarTower_valuationSubring

variable (L) in
/-- **The residue field at `u` is `B ⧸ u`**: the isomorphism of `B ⧸ u` with the residue field of
the valuation ring of `L` at `u` that is induced by the inclusion of `B` in that ring
(`IsDedekindDomain.HeightOneSpectrum.quotientEquivResidueField_mk`). -/
noncomputable def quotientEquivResidueField :
    (B ⧸ u.asIdeal) ≃+* ResidueField (u.valuation L).valuationSubring :=
  haveI := u.isMaximal
  (IsLocalization.AtPrime.equivQuotMaximalIdeal u.asIdeal
    (u.valuation L).valuationSubring).toRingEquiv

/-- The isomorphism of `B ⧸ u` with the residue field at `u` sends the class of `b` to the residue
of `b`. -/
@[simp]
theorem quotientEquivResidueField_mk (b : B) :
    u.quotientEquivResidueField L (Ideal.Quotient.mk u.asIdeal b) =
      residue (u.valuation L).valuationSubring ⟨algebraMap B L b, u.valuation_le_one b⟩ := by
  have := u.isMaximal
  rw [quotientEquivResidueField]
  -- `ResidueField` and `residue` are by definition the quotient by the maximal ideal and its
  -- quotient map, which are what `equivQuotMaximalIdeal_apply_mk` is stated with.
  exact (IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk u.asIdeal _ b).trans
    (congrArg (residue _) (u.algebraMap_valuationSubring b))

end Quotient

variable [Algebra B (u.valuation L).valuationSubring]
  [IsScalarTower B (u.valuation L).valuationSubring L]

/-- An element of `B` outside `u` has nonzero residue at `u`. -/
theorem residue_algebraMap_ne_zero {s : B} (hs : s ∉ u.asIdeal) :
    residue (u.valuation L).valuationSubring (algebraMap B _ s) ≠ 0 := by
  rwa [Ne, residue_eq_zero_iff, u.algebraMap_mem_maximalIdeal_valuationSubring_iff]

/-- **Compatibility on `B` extends to residues at `u`.** Let `ψ` map the residue field at `u` to a
nontrivial ring `Ω`, let `σ` be a ring endomorphism of `Ω`, and let `τ` be a ring endomorphism of
`L` preserving `B` with `ψ (res (τ b)) = σ (ψ (res b))` for `b ∈ B`. Then `τ` preserves the
valuation ring at `u` and satisfies the same identity there: writing `x = b / s` with `s ∉ u`, the
element `τ s` of `B` is outside `u` too, and `τ x = τ b / τ s`. -/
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
  have := u.isLocalization_valuationSubring (K := L)
  -- write `x = b / s` with `s ∉ u`; then `τ x = τ b / τ s`, where `τ s ∈ B` is outside `u` too
  obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj u.asIdeal.primeCompl
    (⟨x, ((u.valuation L).mem_valuationSubring_iff x).mpr hx⟩ : (u.valuation L).valuationSubring)
  obtain ⟨b', hb', hψb⟩ := hτ b
  obtain ⟨s', hs', hψs⟩ := hτ s
  have hs0 := (((u.residue_algebraMap_ne_zero s.property).isUnit.map ψ).map σ)
  have hs'u : s' ∉ u.asIdeal := fun h ↦ hs0.ne_zero <| by
    rw [← hψs, (residue_eq_zero_iff _).mpr
      ((u.algebraMap_mem_maximalIdeal_valuationSubring_iff s').mpr h), map_zero]
  have hunit := IsLocalization.map_units (u.valuation L).valuationSubring
    (⟨s', hs'u⟩ : u.asIdeal.primeCompl)
  set y : (u.valuation L).valuationSubring := algebraMap B _ b' * ↑hunit.unit⁻¹
  have hyO : y * algebraMap B _ s' = algebraMap B _ b' := by simp [y, mul_assoc]
  have hy : (y : L) = τ x := by
    have hL : x * algebraMap B L s = algebraMap B L b := by
      simpa [IsScalarTower.algebraMap_apply B (u.valuation L).valuationSubring L] using
        congrArg Subtype.val hbs
    have hyL : (y : L) * algebraMap B L s' = algebraMap B L b' := by
      simpa [IsScalarTower.algebraMap_apply B (u.valuation L).valuationSubring L] using
        congrArg Subtype.val hyO
    refine mul_right_cancel₀ (fun h0 ↦ hs'u ?_) (hyL.trans ?_)
    · rw [(map_eq_zero_iff _ (IsFractionRing.injective B L)).mp h0]
      exact u.asIdeal.zero_mem
    · rw [← hb', ← hs', ← map_mul, hL]
  refine ⟨((u.valuation L).mem_valuationSubring_iff _).mp (hy ▸ y.property), ?_⟩
  rw [show (⟨τ x, _⟩ : (u.valuation L).valuationSubring) = y from Subtype.ext hy.symm]
  have h1 := congrArg (fun z ↦ ψ (residue _ z)) hyO
  have h2 := congrArg (fun z ↦ ψ (residue _ z)) hbs
  simp only [map_mul] at h1 h2
  rw [hψb, ← h2, map_mul σ, hψs] at h1
  exact hs0.mul_right_cancel h1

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
