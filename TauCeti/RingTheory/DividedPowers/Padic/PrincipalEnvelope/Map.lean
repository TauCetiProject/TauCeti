/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope
public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.CompletedDividedPowers

import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import TauCeti.NumberTheory.Padics.FractionField
import TauCeti.RingTheory.DividedPowers.DPMorphism

/-!
# Functoriality of the principal Fontaine divided power envelope

A ring homomorphism `f : A →+* B` between `ℤ_[p]`-algebras, sending `ξ` into the principal
ideal `(η)`, induces a ring homomorphism from the envelope of `ξ` to the envelope of `η`.
It is the restriction of the localization map `A[1/p] → B[1/p]`. If `f ξ = η * a`, it sends
`ξ ^ n / n!` to `a ^ n * (η ^ n / n!)`. In particular it preserves both the principal divided
power ideal `J₀` and the base-compatible ideal `J = J₀ + p D`, and is a divided power morphism
for each. These maps commute with identity and composition, allowing ring actions preserving
the principal kernel to act on its envelope.

More generally, `RingHom.mapPeriodPDEnvelopeOfMem` only requires the image of `ξ` to
belong to the target's base-compatible divided-power ideal. It preserves this ideal and its
divided powers, but need not preserve `J₀`. This is the form used to extend Witt Frobenius.
The maps preserving `(ξ)` above are instances of this construction.
`RingHom.mapPeriodPDEnvelopeCompletion` extends any ring map between envelopes to their
ordinary `p`-adic completions; it preserves divided powers whenever the algebraic map does.

The construction needs neither regularity of `(p, ξ)` nor injectivity of `f`. Regularity of
`(p, ξ)` enters the universal property and the comparison with Fontaine's residue ring instead.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §2.2 and §2.3.
* [Stacks Project, Section 07H7](https://stacks.math.columbia.edu/tag/07H7).
-/

public noncomputable section

open TauCeti DividedPowers Ideal Nat Topology

namespace TauCeti.periodPDEnvelope

variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [Algebra ℤ_[p] A] (ξ : A)
  {E : Type*} [Semiring E]

/-- Ring maps from the principal envelope are determined by their restrictions to the base ring
and their values on the divided powers `ξ ^ n / n!`. -/
theorem ringHom_ext' {f g : periodPDEnvelope p A ξ →+* E}
    (h : ∀ a : A, f (algebraMap A _ a) = g (algebraMap A _ a))
    (hdp : ∀ n : ℕ, f (dp p A ξ n) = g (dp p A ξ n)) : f = g := by
  ext x
  have hx : x ∈ Algebra.adjoin A (Set.range (dp p A ξ)) := by
    rw [adjoin_range_dp]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨n, rfl⟩ := hy
    exact hdp n
  | algebraMap a => exact h a
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | mul x y _ _ hx hy => simp only [map_mul, hx, hy]

/-- Ring maps from the principal envelope into a ring with no factorial torsion are determined
by their restrictions to the base ring. -/
theorem ringHom_ext (hE : ∀ n : ℕ, IsSMulRegular E (n ! : E))
    {f g : periodPDEnvelope p A ξ →+* E}
    (h : ∀ a : A, f (algebraMap A _ a) = g (algebraMap A _ a)) : f = g := by
  refine ringHom_ext' p A ξ h fun n ↦ hE n ?_
  have he (k : periodPDEnvelope p A ξ →+* E) :
      (n ! : E) * k (dp p A ξ n) = k (algebraMap A _ ξ) ^ n := by
    rw [← map_natCast k, ← map_mul, factorial_mul_dp, map_pow]
  exact (he f).trans ((congrArg (· ^ n) (h ξ)).trans (he g).symm)

end TauCeti.periodPDEnvelope

namespace RingHom

variable {p : ℕ} [Fact p.Prime]
  {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra ℤ_[p] A] [Algebra ℤ_[p] B] [Algebra ℤ_[p] C]
  {ξ : A} {η : B} {ζ : C}

private theorem map_dp_aux (f : A →+* B)
    (F : Localization.Away (p : A) →+* Localization.Away (p : B))
    (hF : ∀ a : A, F (algebraMap A _ a) = algebraMap B _ (f a))
    (h : algebraMap B (periodPDEnvelope p B η) (f ξ) ∈ periodPDEnvelope.pdIdeal p B η)
    (n : ℕ) :
    F (periodPDEnvelope.dp p A ξ n) =
      ((periodPDEnvelope.dividedPowers p B η).dpow n
        (algebraMap B (periodPDEnvelope p B η) (f ξ)) : Localization.Away (p : B)) := by
  simp only [periodPDEnvelope.coe_dp, map_mul, map_pow, hF,
    (PadicInt.isUnit_factorial_localizationAway p A n).map_ringInverse F, map_natCast,
    periodPDEnvelope.coe_dividedPowers_dpow p B η n h, Subalgebra.coe_algebraMap]

/-- A base-ring map whose image of `ξ` belongs to the base-compatible divided-power ideal
of the target envelope induces a map of envelopes. This includes Frobenius lifts, which need
not preserve the distinguished ideal `(ξ)`. -/
def mapPeriodPDEnvelopeOfMem (f : A →+* B)
    (h : algebraMap B (periodPDEnvelope p B η) (f ξ) ∈ periodPDEnvelope.pdIdeal p B η) :
    periodPDEnvelope p A ξ →+* periodPDEnvelope p B η := by
  let F : Localization.Away (p : A) →+* Localization.Away (p : B) :=
    IsLocalization.map (M := Submonoid.powers (p : A))
      (T := Submonoid.powers (p : B)) _ f (by
      rintro x ⟨n, rfl⟩
      exact ⟨n, by simp⟩)
  refine (F.comp (periodPDEnvelope p A ξ).val.toRingHom).codRestrict
    (periodPDEnvelope p B η).toSubring fun ⟨x, hx⟩ ↦ ?_
  -- Induct on the ambient element, independently of its membership proof in the envelope.
  suffices F x ∈ periodPDEnvelope p B η from this
  rw [periodPDEnvelope_eq_adjoin] at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨n, rfl⟩ := hy
    dsimp only
    rw [← periodPDEnvelope.coe_dp p A ξ n,
      map_dp_aux f F (fun a ↦ IsLocalization.map_eq _ a) h n]
    exact ((periodPDEnvelope.dividedPowers p B η).dpow n
      (algebraMap B (periodPDEnvelope p B η) (f ξ))).property
  | algebraMap a =>
    simpa only [F, IsLocalization.map_eq] using (periodPDEnvelope p B η).algebraMap_mem (f a)
  | add x y _ _ hx hy => simpa only [map_add] using (periodPDEnvelope p B η).add_mem hx hy
  | mul x y _ _ hx hy => simpa only [map_mul] using (periodPDEnvelope p B η).mul_mem hx hy

/-- The generalized envelope map is the restriction of the map on localizations at `p`. -/
@[simp]
theorem coe_mapPeriodPDEnvelopeOfMem (f : A →+* B)
    (h : algebraMap B (periodPDEnvelope p B η) (f ξ) ∈ periodPDEnvelope.pdIdeal p B η)
    (x : periodPDEnvelope p A ξ) :
    (f.mapPeriodPDEnvelopeOfMem h x : Localization.Away (p : B)) =
      IsLocalization.map (M := Submonoid.powers (p : A))
        (T := Submonoid.powers (p : B)) _ f (by
          rintro y ⟨n, rfl⟩
          exact ⟨n, by simp⟩) (x : Localization.Away (p : A)) := (rfl)

/-- The generalized envelope map extends the given map on the base ring. -/
@[simp]
theorem mapPeriodPDEnvelopeOfMem_algebraMap (f : A →+* B)
    (h : algebraMap B (periodPDEnvelope p B η) (f ξ) ∈ periodPDEnvelope.pdIdeal p B η) (a : A) :
    f.mapPeriodPDEnvelopeOfMem h (algebraMap A _ a) = algebraMap B _ (f a) := by
  apply Subtype.val_injective
  simp only [coe_mapPeriodPDEnvelopeOfMem, Subalgebra.coe_algebraMap, IsLocalization.map_eq]

/-- The image of `ξ^n/n!` is the divided power of the image of `ξ`. -/
@[simp]
theorem mapPeriodPDEnvelopeOfMem_dp (f : A →+* B)
    (h : algebraMap B (periodPDEnvelope p B η) (f ξ) ∈ periodPDEnvelope.pdIdeal p B η) (n : ℕ) :
    f.mapPeriodPDEnvelopeOfMem h (periodPDEnvelope.dp p A ξ n) =
      (periodPDEnvelope.dividedPowers p B η).dpow n (algebraMap B _ (f ξ)) := by
  apply Subtype.val_injective
  rw [coe_mapPeriodPDEnvelopeOfMem]
  exact map_dp_aux f _ (fun a ↦ IsLocalization.map_eq _ a) h n

/-- If a sub-divided-power ideal contains `p` and the image of `ξ`, the generalized
map sends the base-compatible divided-power ideal into it. -/
theorem map_mapPeriodPDEnvelopeOfMem_pdIdeal_le (f : A →+* B)
    {K : Ideal (periodPDEnvelope p B η)}
    (hK : IsSubDPIdeal (periodPDEnvelope.dividedPowers p B η) K)
    (hp : (p : periodPDEnvelope p B η) ∈ K)
    (hξ : algebraMap B (periodPDEnvelope p B η) (f ξ) ∈ K) :
    (periodPDEnvelope.pdIdeal p A ξ).map (f.mapPeriodPDEnvelopeOfMem (hK.isSubideal hξ)) ≤ K := by
  rw [periodPDEnvelope.pdIdeal_eq_sup p A ξ, Ideal.map_sup, sup_le_iff,
    Ideal.map_le_iff_le_comap, periodPDEnvelope.xiIdeal_le_iff]
  constructor
  · intro n hn
    simpa only [Ideal.mem_comap, mapPeriodPDEnvelopeOfMem_dp] using hK.dpow_mem n hn hξ
  · simpa only [Ideal.map_span, Set.image_singleton, map_natCast,
      Ideal.span_singleton_le_iff_mem] using hp

/-- The generalized envelope map preserves divided powers. -/
theorem isDPMorphism_mapPeriodPDEnvelopeOfMem (f : A →+* B)
    (h : algebraMap B (periodPDEnvelope p B η) (f ξ) ∈ periodPDEnvelope.pdIdeal p B η) :
    IsDPMorphism (periodPDEnvelope.dividedPowers p A ξ)
      (periodPDEnvelope.dividedPowers p B η) (f.mapPeriodPDEnvelopeOfMem h) :=
  isDPMorphism_of_isSMulRegular_factorial _ _ (f.map_mapPeriodPDEnvelopeOfMem_pdIdeal_le
      (IsSubDPIdeal.self _) (periodPDEnvelope.natCast_mem_pdIdeal p B η) h)
    (Subalgebra.isSMulRegular_factorial_localizationAway p _)

/-- The map of principal Fontaine envelopes induced by a ring homomorphism sending `ξ` into
`(η)`. It is the restriction of the map on localizations at `p`. -/
def mapPeriodPDEnvelope (f : A →+* B) (h : η ∣ f ξ) :
    periodPDEnvelope p A ξ →+* periodPDEnvelope p B η :=
  f.mapPeriodPDEnvelopeOfMem (by
    obtain ⟨a, ha⟩ := h
    rw [ha, map_mul]
    exact Ideal.mul_mem_right _ _ (periodPDEnvelope.xiIdeal_le_pdIdeal p B η
      (periodPDEnvelope.algebraMap_mem_xiIdeal p B η)))

/-- The induced envelope map is the restriction of the map on localizations at `p`. -/
@[simp]
theorem coe_mapPeriodPDEnvelope (f : A →+* B) (h : η ∣ f ξ)
    (x : periodPDEnvelope p A ξ) :
    (f.mapPeriodPDEnvelope h x : Localization.Away (p : B)) =
      IsLocalization.map (M := Submonoid.powers (p : A))
        (T := Submonoid.powers (p : B)) _ f (by
          rintro y ⟨n, rfl⟩
          exact ⟨n, by simp⟩) (x : Localization.Away (p : A)) :=
  f.coe_mapPeriodPDEnvelopeOfMem _ x

/-- The induced map agrees with `f` on the base ring. -/
@[simp]
theorem mapPeriodPDEnvelope_algebraMap (f : A →+* B) (h : η ∣ f ξ) (a : A) :
    f.mapPeriodPDEnvelope (p := p) h (algebraMap A _ a) = algebraMap B _ (f a) :=
  f.mapPeriodPDEnvelopeOfMem_algebraMap _ a

/-- If `f ξ = η * a`, the induced map sends the `n`-th divided power of `ξ` to `a ^ n` times
that of `η`. -/
theorem mapPeriodPDEnvelope_dp_of_eq_mul (f : A →+* B) (h : η ∣ f ξ) {a : B}
    (ha : f ξ = η * a) (n : ℕ) :
    f.mapPeriodPDEnvelope (p := p) h (periodPDEnvelope.dp p A ξ n) =
      algebraMap B _ a ^ n * periodPDEnvelope.dp p B η n := by
  simp [mapPeriodPDEnvelope, ha,
    (periodPDEnvelope.dividedPowers p B η).dpow_mul_right
      (periodPDEnvelope.xiIdeal_le_pdIdeal p B η
        (periodPDEnvelope.algebraMap_mem_xiIdeal p B η)),
    periodPDEnvelope.dividedPowers_dpow_algebraMap, mul_comm]

/-- A map sending the chosen generator to the chosen generator preserves its divided powers. -/
@[simp]
theorem mapPeriodPDEnvelope_dp (f : A →+* B) (h : η ∣ f ξ) (hξη : f ξ = η) (n : ℕ) :
    f.mapPeriodPDEnvelope (p := p) h (periodPDEnvelope.dp p A ξ n) =
      periodPDEnvelope.dp p B η n := by
  simpa using f.mapPeriodPDEnvelope_dp_of_eq_mul h (a := 1) (by simpa using hξη) n

/-- The induced envelope map sends the principal divided power ideal into the principal
ideal of the target envelope. -/
theorem map_mapPeriodPDEnvelope_xiIdeal_le (f : A →+* B) (h : η ∣ f ξ) :
    (periodPDEnvelope.xiIdeal p A ξ).map (f.mapPeriodPDEnvelope h) ≤
      periodPDEnvelope.xiIdeal p B η := by
  rw [Ideal.map_le_iff_le_comap, periodPDEnvelope.xiIdeal_le_iff]
  intro n hn
  obtain ⟨a, ha⟩ := h
  rw [Ideal.mem_comap, f.mapPeriodPDEnvelope_dp_of_eq_mul ⟨a, ha⟩ ha]
  exact mul_mem_left _ _ (periodPDEnvelope.dp_mem_xiIdeal p B η hn)

/-- The induced envelope map sends the base-compatible divided power ideal into the
base-compatible ideal of the target envelope. -/
theorem map_mapPeriodPDEnvelope_pdIdeal_le (f : A →+* B) (h : η ∣ f ξ) :
    (periodPDEnvelope.pdIdeal p A ξ).map (f.mapPeriodPDEnvelope h) ≤
      periodPDEnvelope.pdIdeal p B η :=
  (f.isDPMorphism_mapPeriodPDEnvelopeOfMem _).ideal_comp

/-- The envelope map preserves the base-compatible divided powers on `J₀ + p D`. -/
theorem isDPMorphism_mapPeriodPDEnvelope (f : A →+* B) (h : η ∣ f ξ) :
    IsDPMorphism (periodPDEnvelope.dividedPowers p A ξ)
      (periodPDEnvelope.dividedPowers p B η) (f.mapPeriodPDEnvelope h) :=
  f.isDPMorphism_mapPeriodPDEnvelopeOfMem _

/-- The envelope map preserves the principal divided powers on `J₀`. -/
theorem isDPMorphism_mapPeriodPDEnvelope_xiIdeal (f : A →+* B) (h : η ∣ f ξ) :
    IsDPMorphism (periodPDEnvelope.xiIdealDividedPowers p A ξ)
      (periodPDEnvelope.xiIdealDividedPowers p B η) (f.mapPeriodPDEnvelope h) :=
  isDPMorphism_of_isSMulRegular_factorial _ _ (f.map_mapPeriodPDEnvelope_xiIdeal_le h)
    (Subalgebra.isSMulRegular_factorial_localizationAway p _)

/-- The identity of the base ring induces the identity of its principal envelope. -/
@[simp]
theorem mapPeriodPDEnvelope_id :
    (RingHom.id A).mapPeriodPDEnvelope (p := p) (ξ := ξ) (dvd_refl ξ) =
      RingHom.id (periodPDEnvelope p A ξ) := by
  apply periodPDEnvelope.ringHom_ext p A ξ (Subalgebra.isSMulRegular_factorial_localizationAway p _)
  intro a
  simp

/-- Maps of principal Fontaine envelopes respect composition. -/
theorem mapPeriodPDEnvelope_comp (f : A →+* B) (g : B →+* C)
    (hf : η ∣ f ξ) (hg : ζ ∣ g η) :
    (g.comp f).mapPeriodPDEnvelope (p := p) (hg.trans (map_dvd g hf)) =
      (g.mapPeriodPDEnvelope hg).comp (f.mapPeriodPDEnvelope hf) := by
  apply periodPDEnvelope.ringHom_ext p A ξ (Subalgebra.isSMulRegular_factorial_localizationAway p _)
  intro a
  simp

section Completion

local notation "D" => periodPDEnvelope p A ξ
local notation "E" => periodPDEnvelope p B η
local notation "Dhat" => periodPDEnvelopeCompletion p A ξ
local notation "Ehat" => periodPDEnvelopeCompletion p B η
local notation "I" => Ideal.span {(p : D)}
local notation "IE" => Ideal.span {(p : E)}

/-- Use the canonical integer algebra to complete ring maps between envelopes. -/
local instance : Algebra ℤ D := Ring.toIntAlgebra _

/-- The continuous extension of a ring map between principal envelopes to their
ordinary `p`-adic completions. -/
def mapPeriodPDEnvelopeCompletion (f : D →+* E) : Dhat →+* Ehat :=
  (AdicCompletion.mapₐ f.toIntAlgHom Ideal.span_natCast_le_comap).toRingHom

/-- The completed map agrees with the given map on the algebraic envelope. -/
@[simp]
theorem mapPeriodPDEnvelopeCompletion_of (f : D →+* E) (x : D) :
    f.mapPeriodPDEnvelopeCompletion (algebraMap D Dhat x) =
      algebraMap E Ehat (f x) :=
  AdicCompletion.mapₐ_of f.toIntAlgHom Ideal.span_natCast_le_comap x

/-- A completed envelope map is continuous for the `p`-adic topologies. -/
theorem continuous_mapPeriodPDEnvelopeCompletion (f : D →+* E) :
    Continuous f.mapPeriodPDEnvelopeCompletion := by
  apply ((periodPDEnvelopeCompletion.isAdic p A ξ).continuous_iff_exists_pos_pow_map_le
    (periodPDEnvelopeCompletion.isAdic p B η)).mpr
  exact ⟨1, Nat.one_pos, by simp⟩

/-- Reduction of a completed envelope map is the induced map modulo `p^n`. -/
@[simp]
theorem evalₐ_mapPeriodPDEnvelopeCompletion (f : D →+* E) (n : ℕ) (x : Dhat) :
    AdicCompletion.evalₐ IE n (f.mapPeriodPDEnvelopeCompletion x) =
      Ideal.quotientMap (IE ^ n) f
        ((Ideal.pow_right_mono Ideal.span_natCast_le_comap n).trans (Ideal.le_comap_pow _ n))
        (AdicCompletion.evalₐ I n x) :=
  AdicCompletion.evalₐ_mapₐ f.toIntAlgHom Ideal.span_natCast_le_comap n x

/-- A ring map on the completions is determined by its values on the algebraic envelope.
Continuity need not be assumed separately. -/
theorem mapPeriodPDEnvelopeCompletion_unique (f : D →+* E) (g : Dhat →+* Ehat)
    (hg : ∀ x : D, g (algebraMap D Dhat x) = algebraMap E Ehat (f x)) :
    g = f.mapPeriodPDEnvelopeCompletion := by
  apply AdicCompletion.ringHom_ext (J := Ideal.span {(p : Ehat)})
    (Submodule.fg_span_singleton _)
  · simp
  · simp
  · exact RingHom.ext fun x ↦ by simpa using hg x

/-- Completed envelope maps respect identity. -/
@[simp]
theorem mapPeriodPDEnvelopeCompletion_id :
    (RingHom.id D).mapPeriodPDEnvelopeCompletion = RingHom.id Dhat := by
  symm
  apply mapPeriodPDEnvelopeCompletion_unique
  intro x
  rfl

/-- Completed envelope maps respect composition. -/
theorem mapPeriodPDEnvelopeCompletion_comp (f : D →+* E)
    (g : E →+* periodPDEnvelope p C ζ) :
    (g.comp f).mapPeriodPDEnvelopeCompletion =
      g.mapPeriodPDEnvelopeCompletion.comp f.mapPeriodPDEnvelopeCompletion := by
  symm
  apply mapPeriodPDEnvelopeCompletion_unique
  intro x
  simp

/-- An ideal-image estimate on the algebraic divided-power ideal extends to the
completions by extending the target ideal. -/
theorem map_mapPeriodPDEnvelopeCompletion_pdIdeal_le (f : D →+* E) {K : Ideal E}
    (hf : (periodPDEnvelope.pdIdeal p A ξ).map f ≤ K) :
    (periodPDEnvelopeCompletion.pdIdeal p A ξ).map f.mapPeriodPDEnvelopeCompletion ≤
      K.map (algebraMap E Ehat) := by
  rw [periodPDEnvelopeCompletion.pdIdeal_def p A ξ,
    Ideal.map_map, Ideal.map_le_iff_le_comap]
  intro x hx
  simpa only [Ideal.mem_comap, RingHom.comp_apply, mapPeriodPDEnvelopeCompletion_of] using
    Ideal.mem_map_of_mem (algebraMap E Ehat) (hf (Ideal.mem_map_of_mem f hx))

/-- Completion preserves divided-power morphisms between principal envelopes. -/
theorem isDPMorphism_mapPeriodPDEnvelopeCompletion (f : D →+* E)
    (hf : IsDPMorphism (periodPDEnvelope.dividedPowers p A ξ)
      (periodPDEnvelope.dividedPowers p B η) f) :
    IsDPMorphism (periodPDEnvelopeCompletion.dividedPowers p A ξ)
      (periodPDEnvelopeCompletion.dividedPowers p B η) f.mapPeriodPDEnvelopeCompletion := by
  apply IsDPMorphism.of_comp _ _ _ (algebraMap D Dhat) f.mapPeriodPDEnvelopeCompletion
    (periodPDEnvelopeCompletion.pdIdeal_def p A ξ)
    (periodPDEnvelopeCompletion.isDPMorphism_algebraMap_completion p A ξ)
  have he : f.mapPeriodPDEnvelopeCompletion.comp (algebraMap D Dhat) =
      (algebraMap E Ehat).comp f := RingHom.ext (mapPeriodPDEnvelopeCompletion_of f)
  rw [he]
  exact (periodPDEnvelopeCompletion.isDPMorphism_algebraMap_completion p B η).comp _ hf

end Completion

end RingHom

namespace TauCeti.periodPDEnvelope

/-- The inclusion for a multiple of the generator is induced by the identity on the base ring. -/
theorem toRingHom_inclusion_eq_mapPeriodPDEnvelope (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [Algebra ℤ_[p] A] {ξ : A} (a : A) :
    (Subalgebra.inclusion (periodPDEnvelope_mul_left_le p A a)).toRingHom =
      (RingHom.id A).mapPeriodPDEnvelope (p := p) (ξ := a * ξ) (dvd_mul_left ξ a) := by
  apply ringHom_ext p A (a * ξ) (Subalgebra.isSMulRegular_factorial_localizationAway p _)
  intro x
  simp

end TauCeti.periodPDEnvelope

namespace RingEquiv

variable {p : ℕ} [Fact p.Prime] {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra ℤ_[p] A] [Algebra ℤ_[p] B] [Algebra ℤ_[p] C] {ξ : A} {η : B} {ζ : C}

/-- A ring equivalence identifying the principal ideals of `ξ` and `η` induces an equivalence
of their Fontaine envelopes. -/
def mapPeriodPDEnvelope (e : A ≃+* B) (h : η ∣ e ξ) (h' : ξ ∣ e.symm η) :
    periodPDEnvelope p A ξ ≃+* periodPDEnvelope p B η :=
  RingEquiv.ofRingHom ((e : A →+* B).mapPeriodPDEnvelope h)
    ((e.symm : B →+* A).mapPeriodPDEnvelope h')
    (by
      apply periodPDEnvelope.ringHom_ext p B η
        (Subalgebra.isSMulRegular_factorial_localizationAway p _)
      intro b
      simp [(e : A →+* B).mapPeriodPDEnvelope_algebraMap h,
        (e.symm : B →+* A).mapPeriodPDEnvelope_algebraMap h'])
    (by
      apply periodPDEnvelope.ringHom_ext p A ξ
        (Subalgebra.isSMulRegular_factorial_localizationAway p _)
      intro a
      simp [(e : A →+* B).mapPeriodPDEnvelope_algebraMap h,
        (e.symm : B →+* A).mapPeriodPDEnvelope_algebraMap h'])

/-- The forward homomorphism of the induced equivalence is the induced envelope map. -/
@[simp]
theorem toRingHom_mapPeriodPDEnvelope (e : A ≃+* B) (h : η ∣ e ξ) (h' : ξ ∣ e.symm η) :
    (e.mapPeriodPDEnvelope (p := p) h h' : periodPDEnvelope p A ξ →+* periodPDEnvelope p B η) =
      (e : A →+* B).mapPeriodPDEnvelope h :=
  (rfl)

/-- The induced equivalence acts by the induced envelope homomorphism. -/
@[simp]
theorem mapPeriodPDEnvelope_apply (e : A ≃+* B) (h : η ∣ e ξ) (h' : ξ ∣ e.symm η)
    (x : periodPDEnvelope p A ξ) :
    e.mapPeriodPDEnvelope h h' x = (e : A →+* B).mapPeriodPDEnvelope h x :=
  (rfl)

/-- The identity equivalence induces the identity equivalence of principal envelopes. -/
@[simp]
theorem mapPeriodPDEnvelope_refl :
    (RingEquiv.refl A).mapPeriodPDEnvelope (p := p) (ξ := ξ) (η := ξ) (by simp) (by simp) =
      RingEquiv.refl (periodPDEnvelope p A ξ) := by
  apply RingEquiv.toRingHom_injective
  simp

/-- Equivalences of principal Fontaine envelopes respect composition. -/
theorem mapPeriodPDEnvelope_trans (e : A ≃+* B) (f : B ≃+* C)
    (he : η ∣ e ξ) (he' : ξ ∣ e.symm η) (hf : ζ ∣ f η) (hf' : η ∣ f.symm ζ) :
    (e.trans f).mapPeriodPDEnvelope (p := p)
        (hf.trans (map_dvd f he)) (he'.trans (map_dvd e.symm hf')) =
      (e.mapPeriodPDEnvelope he he').trans (f.mapPeriodPDEnvelope hf hf') := by
  apply RingEquiv.toRingHom_injective
  apply periodPDEnvelope.ringHom_ext p A ξ (Subalgebra.isSMulRegular_factorial_localizationAway p _)
  intro a
  simp [(e : A →+* B).mapPeriodPDEnvelope_algebraMap he,
    (f : B →+* C).mapPeriodPDEnvelope_algebraMap hf]

/-- Inverting an induced envelope equivalence agrees with inducing the inverse equivalence. -/
@[simp]
theorem mapPeriodPDEnvelope_symm (e : A ≃+* B) (h : η ∣ e ξ) (h' : ξ ∣ e.symm η) :
    (e.mapPeriodPDEnvelope (p := p) h h').symm =
      e.symm.mapPeriodPDEnvelope h' (by simpa using h) :=
  (rfl)

/-- The equivalence of envelopes identifies the principal divided power ideals. -/
theorem map_mapPeriodPDEnvelope_xiIdeal (e : A ≃+* B) (h : η ∣ e ξ) (h' : ξ ∣ e.symm η) :
    (periodPDEnvelope.xiIdeal p A ξ).map (e.mapPeriodPDEnvelope (p := p) h h' :
        periodPDEnvelope p A ξ →+* periodPDEnvelope p B η) =
      periodPDEnvelope.xiIdeal p B η := by
  refine le_antisymm ((e : A →+* B).map_mapPeriodPDEnvelope_xiIdeal_le h) fun y hy ↦ ?_
  apply (Ideal.mem_map_of_equiv (e.mapPeriodPDEnvelope h h') y).mpr
  refine ⟨(e.mapPeriodPDEnvelope h h').symm y, ?_, (e.mapPeriodPDEnvelope h h').apply_symm_apply y⟩
  simpa only [mapPeriodPDEnvelope_symm, mapPeriodPDEnvelope_apply, Ideal.mem_comap] using
    (Ideal.map_le_iff_le_comap.mp ((e.symm : B →+* A).map_mapPeriodPDEnvelope_xiIdeal_le h')) hy

/-- The equivalence of envelopes identifies the base-compatible divided power ideals. -/
theorem map_mapPeriodPDEnvelope_pdIdeal (e : A ≃+* B) (h : η ∣ e ξ) (h' : ξ ∣ e.symm η) :
    (periodPDEnvelope.pdIdeal p A ξ).map (e.mapPeriodPDEnvelope (p := p) h h' :
        periodPDEnvelope p A ξ →+* periodPDEnvelope p B η) =
      periodPDEnvelope.pdIdeal p B η := by
  rw [periodPDEnvelope.pdIdeal_eq_sup, periodPDEnvelope.pdIdeal_eq_sup,
    Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast,
    e.map_mapPeriodPDEnvelope_xiIdeal h h']

end RingEquiv
