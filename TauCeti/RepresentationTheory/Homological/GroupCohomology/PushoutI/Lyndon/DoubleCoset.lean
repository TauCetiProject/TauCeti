/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction.DoubleCoset
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.PushoutI.Lyndon
import TauCeti.RepresentationTheory.Homological.GroupCohomology.PushoutI.Lyndon.Corestriction

/-!
# Double cosets acting on the Lyndon sequence of an amalgam

Let `𝒢` be a group and `A` a representation of `𝒢`. An element `s : 𝒢` and two subgroups `Γ'`, `Γ`
such that `Γ ∩ sΓ's⁻¹` has finite index in `Γ` define the double-coset map
`TauCeti.groupCohomology.doubleCosetTerm Γ' Γ A s n : Hⁿ(Γ', A) → Hⁿ(Γ, A)`: restriction to
`Γ' ∩ s⁻¹Γs`, conjugation by `s` with the action `a ↦ s • a` on the coefficients, and corestriction
to `Γ`.

Suppose that `Γ` is the amalgam `P false ∗_Δ P true` of two of its subgroups along a common subgroup
`Δ`, and `Γ'` the amalgam `P' false ∗_Δ' P' true`. The double coset of `s` *preserves the diagram*
when

* `s⁻¹xs ∈ P' b` for every `x ∈ P b` with `s⁻¹xs ∈ Γ'`, for both factors;
* `Γ s Γ' = Δ s Γ'`, that is, `Δ` meets every coset of `Γ ∩ sΓ's⁻¹` in `Γ`.

Then the double-coset maps of `s` on `Γ`, on the two factors and on `Δ` commute with the three maps
of the Lyndon sequences of the two amalgams, so that they form a morphism of long exact sequences.
For `Γ' = Γ` this is the action of a double-coset operator on the Lyndon sequence. Each theorem
assumes only the part of these conditions that it needs.

The representation `A` restricted to `Δ` in one step and in two steps through `P b` and `Γ` are
definitionally equal, because the inclusions of subgroups do not change the underlying element of
`𝒢`. The statements use this, for instance to apply `doubleCosetTerm Δ' Δ A s n` to a class on `Δ'`
in the Lyndon sequence of `Γ'`.

## Main results

* `TauCeti.groupCohomology.amalgamRes_doubleCosetTerm`,
  `TauCeti.groupCohomology.amalgamDiff_doubleCosetTerm`,
  `TauCeti.groupCohomology.amalgamδ_doubleCosetTerm`: the double-coset maps commute with the
  restrictions to the factors, with the difference of the restrictions to `Δ`, and with the
  connecting maps.

## References

* J.-P. Serre, *Trees*, Springer, 1980, Chapter II, §2.8.
* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent.
  Math. 211 (2018), proof of Lemma 9.6.
-/

public section

noncomputable section

open CategoryTheory Monoid _root_.Rep

namespace TauCeti.groupCohomology

open _root_.groupCohomology

universe u

variable {k 𝒢 : Type u} [CommRing k] [Group 𝒢]

/-! ### The compatible pair of a double coset -/

section Pair

variable (A : Rep.{u} k 𝒢) (s : 𝒢) {J J' I I' : Subgroup 𝒢}

private theorem conj_mem (y : (mackeySubgroup s J' J).subgroupOf J) :
    s⁻¹ * J.subtype.comp ((mackeySubgroup s J' J).subgroupOf J).subtype y * s ∈ J' :=
  (mem_mackeySubgroup_iff.mp (Subgroup.mem_subgroupOf.mp y.property)).2

variable (J J') in
/-- Conjugation `y ↦ s⁻¹ys` from `J ∩ sJ's⁻¹`, read inside `J`, to `J'`. -/
private abbrev conjHom : (mackeySubgroup s J' J).subgroupOf J →* J' :=
  conjResHom J' (J.subtype.comp ((mackeySubgroup s J' J).subgroupOf J).subtype) s (conj_mem s)

variable (J J') in
/-- The action `a ↦ s • a` on the coefficients, compatible with `conjHom`. -/
private abbrev conjCoeff : res (conjHom s J J') (res J'.subtype A) ⟶
    res ((mackeySubgroup s J' J).subgroupOf J).subtype (res J.subtype A) :=
  conjResCoeff A J' (J.subtype.comp ((mackeySubgroup s J' J).subgroupOf J).subtype) s (conj_mem s)

private theorem conjCoeff_hom_toLinearMap : (conjCoeff A s J J').hom.toLinearMap = A.ρ s :=
  conjResCoeff_hom_toLinearMap A J' _ s _

private theorem doubleCosetTerm_eq [(mackeySubgroup s J' J).IsFiniteRelIndex J] (n : ℕ) :
    doubleCosetTerm J' J A s n = map (conjHom s J J') (conjCoeff A s J J') n ≫
      corestriction ((mackeySubgroup s J' J).subgroupOf J) (res J.subtype A) n := by
  rw [doubleCosetTerm_def, conjRes_def]

variable {s} in
private theorem mem_mackeySubgroup_subgroupOf_iff (hI : I ≤ J) (hI' : I' ≤ J')
    (hs : ∀ x ∈ I, s⁻¹ * x * s ∈ J' → s⁻¹ * x * s ∈ I') (x : I) :
    x ∈ (mackeySubgroup s I' I).subgroupOf I ↔
      Subgroup.inclusion hI x ∈ (mackeySubgroup s J' J).subgroupOf J := by
  simp only [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff, Subgroup.coe_inclusion]
  exact ⟨fun h ↦ ⟨hI h.1, hI' h.2⟩, fun h ↦ ⟨x.property, hs x x.property h.2⟩⟩

private theorem conjHom_inclusion (hI : I ≤ J) (hI' : I' ≤ J')
    (x : (mackeySubgroup s I' I).subgroupOf I) (y : (mackeySubgroup s J' J).subgroupOf J)
    (h : (y : J) = Subgroup.inclusion hI x) :
    conjHom s J J' y = Subgroup.inclusion hI' (conjHom s I I' x) := by
  ext
  simp [h]

variable {s} in
private theorem surjective_quotient_mackeySubgroup (hI : I ≤ J)
    (hs : ∀ g ∈ J, ∃ x ∈ I, x⁻¹ * g ∈ mackeySubgroup s J' J) :
    Function.Surjective fun x : I ↦
      (Subgroup.inclusion hI x : J ⧸ (mackeySubgroup s J' J).subgroupOf J) := fun q ↦ by
  induction q using QuotientGroup.induction_on with | H g => ?_
  obtain ⟨x, hx, h⟩ := hs g g.property
  exact ⟨⟨x, hx⟩, QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 h)⟩

end Pair

/-! ### Equivariance of the Lyndon sequence -/

variable {Γ Γ' Δ Δ' : Subgroup 𝒢} {P P' : Bool → Subgroup 𝒢} (hP : ∀ b, P b ≤ Γ)
  (hP' : ∀ b, P' b ≤ Γ') (hΔ : ∀ b, Δ ≤ P b) (hΔ' : ∀ b, Δ' ≤ P' b)
  (A : Rep.{u} k 𝒢) (n : ℕ) {s : 𝒢}

/-- **Double-coset maps commute with the restrictions to the factors**, if conjugation by `s⁻¹`
sends an element of `P b` that it sends into `Γ'` into `P' b`, and if `Γ s Γ' = P b s Γ'` for both
`b`. -/
theorem amalgamRes_doubleCosetTerm [(mackeySubgroup s Γ' Γ).IsFiniteRelIndex Γ]
    [∀ b, (mackeySubgroup s (P' b) (P b)).IsFiniteRelIndex (P b)]
    (hsP : ∀ b, ∀ x ∈ P b, s⁻¹ * x * s ∈ Γ' → s⁻¹ * x * s ∈ P' b)
    (hsΓ : ∀ b, ∀ g ∈ Γ, ∃ x ∈ P b, x⁻¹ * g ∈ mackeySubgroup s Γ' Γ)
    (z : groupCohomology (res Γ'.subtype A) n) :
    (res Γ.subtype A).amalgamRes n (fun b ↦ Subgroup.inclusion (hP b))
        (doubleCosetTerm Γ' Γ A s n z) =
      (doubleCosetTerm (P' false) (P false) A s n
          ((res Γ'.subtype A).amalgamRes n (fun b ↦ Subgroup.inclusion (hP' b)) z).1,
        doubleCosetTerm (P' true) (P true) A s n
          ((res Γ'.subtype A).amalgamRes n (fun b ↦ Subgroup.inclusion (hP' b)) z).2) := by
  rw [doubleCosetTerm_eq, doubleCosetTerm_eq, doubleCosetTerm_eq]
  exact Rep.amalgamRes_corestriction_map (res Γ.subtype A) n
    (fun b ↦ mem_mackeySubgroup_subgroupOf_iff (hP b) (hP' b) (hsP b))
    (fun b ↦ surjective_quotient_mackeySubgroup (hP b) (hsΓ b))
    (fun b ↦ conjHom_inclusion s (hP b) (hP' b)) (conjCoeff A s Γ Γ')
    (fun b ↦ conjCoeff A s (P b) (P' b))
    (fun b ↦ (conjCoeff_hom_toLinearMap A s).trans (conjCoeff_hom_toLinearMap A s).symm) z

/-- **Double-coset maps commute with the difference of the restrictions**, if for both `b`
conjugation by `s⁻¹` sends an element of `Δ` that it sends into `P' b` into `Δ'`, and
`P b s P' b = Δ s P' b`. Both conditions hold when the double coset of `s` preserves the diagrams of
two amalgams `Γ` and `Γ'`, that is, under the hypotheses of
`TauCeti.groupCohomology.amalgamδ_doubleCosetTerm`. -/
theorem amalgamDiff_doubleCosetTerm [∀ b, (mackeySubgroup s (P' b) (P b)).IsFiniteRelIndex (P b)]
    [(mackeySubgroup s Δ' Δ).IsFiniteRelIndex Δ]
    (hsΔ : ∀ b, ∀ x ∈ Δ, s⁻¹ * x * s ∈ P' b → s⁻¹ * x * s ∈ Δ')
    (hsP : ∀ b, ∀ g ∈ P b, ∃ x ∈ Δ, x⁻¹ * g ∈ mackeySubgroup s (P' b) (P b))
    (z : groupCohomology (res (P' false).subtype A) n ×
      groupCohomology (res (P' true).subtype A) n) :
    (res Γ.subtype A).amalgamDiff n (j := fun b ↦ Subgroup.inclusion (hP b))
        (φ := fun b ↦ Subgroup.inclusion (hΔ b)) rfl
        (doubleCosetTerm (P' false) (P false) A s n z.1,
          doubleCosetTerm (P' true) (P true) A s n z.2) =
      doubleCosetTerm Δ' Δ A s n
        ((res Γ'.subtype A).amalgamDiff n (j := fun b ↦ Subgroup.inclusion (hP' b))
          (φ := fun b ↦ Subgroup.inclusion (hΔ' b)) rfl z) := by
  rw [doubleCosetTerm_eq, doubleCosetTerm_eq, doubleCosetTerm_eq]
  exact Rep.amalgamDiff_corestriction_map (M' := res Γ'.subtype A)
    (φ := fun b ↦ Subgroup.inclusion (hΔ b)) (j := fun b ↦ Subgroup.inclusion (hP b))
    (φ' := fun b ↦ Subgroup.inclusion (hΔ' b)) (j' := fun b ↦ Subgroup.inclusion (hP' b))
    (fK := fun b ↦ conjHom s (P b) (P' b)) (fH := conjHom s Δ Δ') (res Γ.subtype A) n rfl rfl
    (fun b ↦ mem_mackeySubgroup_subgroupOf_iff (hΔ b) (hΔ' b) (hsΔ b))
    (fun b ↦ surjective_quotient_mackeySubgroup (hΔ b) (hsP b))
    (fun b ↦ conjHom_inclusion s (hΔ b) (hΔ' b)) (fun b ↦ conjCoeff A s (P b) (P' b))
    (conjCoeff A s Δ Δ')
    (fun b ↦ (conjCoeff_hom_toLinearMap A s (J := P b) (J' := P' b)).trans
      (conjCoeff_hom_toLinearMap A s (J := Δ) (J' := Δ')).symm) z

/-- In an amalgam of two subgroups, the intersection of the factors is the amalgamated subgroup. -/
private theorem inf_le_of_lift_bijective {Γ Δ : Subgroup 𝒢} {P : Bool → Subgroup 𝒢}
    (hP : ∀ b, P b ≤ Γ) (hΔ : ∀ b, Δ ≤ P b)
    (h : Function.Bijective (PushoutI.lift (φ := fun b ↦ Subgroup.inclusion (hΔ b))
      (fun b ↦ Subgroup.inclusion (hP b))
      (Subgroup.inclusion ((hΔ false).trans (hP false))) fun _ ↦ rfl)) :
    P false ⊓ P true ≤ Δ := by
  rintro x ⟨hx₀, hx₁⟩
  let φ (b : Bool) : Δ →* P b := Subgroup.inclusion (hΔ b)
  have hof (b : Bool) (g : P b) :=
    PushoutI.lift_of (φ := φ) (fun b ↦ Subgroup.inclusion (hP b))
      (Subgroup.inclusion ((hΔ false).trans (hP false))) (fun _ ↦ rfl) g
  have hx : PushoutI.of (φ := φ) false ⟨x, hx₀⟩ = PushoutI.of (φ := φ) true ⟨x, hx₁⟩ :=
    h.injective <| (hof false ⟨x, hx₀⟩).trans (hof true ⟨x, hx₁⟩).symm
  obtain ⟨y, hy⟩ : PushoutI.of (φ := φ) false ⟨x, hx₀⟩ ∈ (PushoutI.base φ).range := by
    rw [← PushoutI.inf_of_range_eq_base_range (fun b ↦ Subgroup.inclusion_injective (hΔ b))
      Bool.false_ne_true]
    exact ⟨⟨_, rfl⟩, ⟨_, hx.symm⟩⟩
  have hxy : (y : 𝒢) = x := congrArg Subtype.val <|
    (PushoutI.lift_base (φ := φ) (fun b ↦ Subgroup.inclusion (hP b))
      (Subgroup.inclusion ((hΔ false).trans (hP false))) (fun _ ↦ rfl) y).symm.trans
      ((congrArg _ hy).trans (hof false ⟨x, hx₀⟩))
  exact hxy ▸ y.property

/-- **Double-coset maps commute with the connecting maps** of the Lyndon sequences of two amalgams
`Γ = P false ∗_Δ P true` and `Γ' = P' false ∗_Δ' P' true`, if conjugation by `s⁻¹` sends an element
of `P b` that it sends into `Γ'` into `P' b`, and if `Γ s Γ' = Δ s Γ'`. -/
theorem amalgamδ_doubleCosetTerm [(mackeySubgroup s Γ' Γ).IsFiniteRelIndex Γ]
    [(mackeySubgroup s Δ' Δ).IsFiniteRelIndex Δ]
    (h : Function.Bijective (PushoutI.lift (φ := fun b ↦ Subgroup.inclusion (hΔ b))
      (fun b ↦ Subgroup.inclusion (hP b))
      (Subgroup.inclusion ((hΔ false).trans (hP false))) fun _ ↦ rfl))
    (h' : Function.Bijective (PushoutI.lift (φ := fun b ↦ Subgroup.inclusion (hΔ' b))
      (fun b ↦ Subgroup.inclusion (hP' b))
      (Subgroup.inclusion ((hΔ' false).trans (hP' false))) fun _ ↦ rfl))
    (hsP : ∀ b, ∀ x ∈ P b, s⁻¹ * x * s ∈ Γ' → s⁻¹ * x * s ∈ P' b)
    (hsΓ : ∀ g ∈ Γ, ∃ x ∈ Δ, x⁻¹ * g ∈ mackeySubgroup s Γ' Γ)
    (z : groupCohomology (res Δ'.subtype A) n) :
    doubleCosetTerm Γ' Γ A s (n + 1) ((res Γ'.subtype A).amalgamδ n
        (fun b ↦ Subgroup.inclusion_injective (hΔ' b)) h' z) =
      (res Γ.subtype A).amalgamδ n (fun b ↦ Subgroup.inclusion_injective (hΔ b)) h
        (doubleCosetTerm Δ' Δ A s n z) := by
  -- `Δ'` is the intersection of the two factors of `Γ'`.
  have hsΔ (x : 𝒢) (hx : x ∈ Δ) (hxs : s⁻¹ * x * s ∈ Γ') : s⁻¹ * x * s ∈ Δ' :=
    inf_le_of_lift_bijective hP' hΔ' h'
      ⟨hsP false x (hΔ false hx) hxs, hsP true x (hΔ true hx) hxs⟩
  rw [doubleCosetTerm_eq, doubleCosetTerm_eq]
  exact Rep.amalgamδ_corestriction_map (res Γ.subtype A) n _ h _ h'
    (fun b ↦ mem_mackeySubgroup_subgroupOf_iff (hP b) (hP' b) (hsP b))
    (mem_mackeySubgroup_subgroupOf_iff ((hΔ false).trans (hP false))
      ((hΔ' false).trans (hP' false)) hsΔ)
    (surjective_quotient_mackeySubgroup ((hΔ false).trans (hP false)) hsΓ)
    (fun b ↦ conjHom_inclusion s (hP b) (hP' b))
    (conjHom_inclusion s ((hΔ false).trans (hP false)) ((hΔ' false).trans (hP' false)))
    (conjCoeff A s Γ Γ') (conjCoeff A s Δ Δ')
    ((conjCoeff_hom_toLinearMap A s).trans (conjCoeff_hom_toLinearMap A s).symm) z

end TauCeti.groupCohomology
