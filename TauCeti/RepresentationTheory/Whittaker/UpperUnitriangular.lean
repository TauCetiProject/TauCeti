/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Whittaker.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Normalizer
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Descent

/-!
# Whittaker data for the upper-unitriangular group

Let `F` be a topological field and `ψ` a nontrivial continuous unitary character of `F` such that
every continuous unitary character of `F` is `x ↦ ψ (a x)` for some `a`. This holds for every
nontrivial continuous `ψ` over a nonarchimedean local field, and for the standard characters of
`ℝ` and `ℂ`. Then the continuous unitary characters of the upper-unitriangular group `Uₙ₊₁(F)` are
`u ↦ ψ (∑ᵢ aᵢ uᵢ,ᵢ₊₁)`, and the generic ones are those with all `aᵢ ≠ 0`. For an upper-triangular
matrix `g`, precomposition with `u ↦ g u g⁻¹` multiplies the coefficient `aᵢ` by the value
`gᵢᵢ / gᵢ₊₁,ᵢ₊₁` of the simple root. The conjugate of a character by `g`, in the sense of the left
action on `TauCeti.SubgroupCharacter`, is its composition with `u ↦ g⁻¹ u g`, so this action divides
`aᵢ` by the same value.

Let `H` be a topological group with a topology-inducing homomorphism to `GLₙ₊₁(F)` whose image
contains `Uₙ₊₁(F)`, such as `SLₙ₊₁(F)`. The Whittaker data of `H` are then the quotient of `(Fˣ)ⁿ`
by the values of the simple roots on the upper-triangular elements of `H`.

## Main declarations

* `TauCeti.WhittakerDatum.OfHom`: the Whittaker data of `H`, for a homomorphism `H → GLₙ₊₁(F)`.
* `TauCeti.SubgroupCharacter.isGeneric_adjacentContinuousChar_comp_subgroupComap`: characters with
  invertible coefficients are generic.
* `TauCeti.SubgroupCharacter.smul_mk_eq_self_iff_mem_center`: an element of `H` that is diagonal in
  `GLₙ₊₁(F)` fixes a generic character exactly when it is central in `H`.
* `TauCeti.WhittakerDatum.equivOfIsInducing`: the Whittaker data of `H`.

## References

* W. T. Gan, B. H. Gross, D. Prasad, *Symplectic local root numbers, central critical L-values,
  and restriction problems in the representation theory of classical groups*, Astérisque 346
  (2012), §9.
-/

public section

open Matrix Topology

namespace TauCeti

namespace SubgroupCharacter

open UpperUnitriangularGroup

section Ring

variable {R : Type*} [Ring R] [TopologicalSpace R] {n : ℕ} {H : Type*} [Group H]
  [TopologicalSpace H] {φ : H →ₜ* GL (Fin (n + 1)) R}

/-- The pullback of a character of `Uₙ₊₁(R)` is generic exactly when the character is regular. -/
theorem isGeneric_comp_subgroupComap_iff
    (hU : upperUnitriangularGroup (Fin (n + 1)) R ≤ (φ : H →* GL (Fin (n + 1)) R).range)
    {χ : upperUnitriangularGroup (Fin (n + 1)) R →ₜ* Circle} :
    (SubgroupCharacter.mk _ (χ.comp (φ.subgroupComap _))).IsGeneric
      (fun i : Fin n ↦ (simpleRootSubgroup R i).comap (φ : H →* _)) ↔
      IsRegularChar (χ : upperUnitriangularGroup (Fin (n + 1)) R →* Circle) := by
  have hmem (i : Fin n) (x : (upperUnitriangularGroup (Fin (n + 1)) R).comap (φ : H →* _)) :
      (x : H) ∈ (simpleRootSubgroup R i).comap (φ : H →* _) ↔
        ∃ c, UpperUnitriangularGroup.transvection i.castSucc_lt_succ c = φ.subgroupComap _ x := by
    simp only [Subgroup.mem_comap, mem_simpleRootSubgroup_iff, Subtype.ext_iff, coe_transvection,
      ContinuousMonoidHom.subgroupComap_apply_coe, MonoidHom.coe_ofClass]
  rw [SubgroupCharacter.isGeneric_def, isRegularChar_def]
  simp only [hmem, ContinuousMonoidHom.coe_comp, Function.comp_apply]
  have hsurj := ContinuousMonoidHom.subgroupComap_surjective_iff.2 hU
  refine forall_congr' fun i ↦ ?_
  rw [← hsurj.exists (p := fun u ↦ (∃ c, UpperUnitriangularGroup.transvection
    i.castSucc_lt_succ c = u) ∧ χ u ≠ 1), exists_exists_eq_and]
  simp only [MonoidHom.coe_ofClass]

/-- The pullback to `H` of the character `u ↦ ψ (∑ᵢ aᵢ uᵢ,ᵢ₊₁)` with invertible coefficients `a` is
generic. -/
theorem isGeneric_adjacentContinuousChar_comp_subgroupComap [IsTopologicalRing R]
    {ψ : AddChar R Circle} (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hU : upperUnitriangularGroup (Fin (n + 1)) R ≤ (φ : H →* GL (Fin (n + 1)) R).range)
    (a : Fin n → Rˣ) :
    (SubgroupCharacter.mk _ ((adjacentContinuousChar hψ fun i ↦ (a i : R)).comp
      (φ.subgroupComap _))).IsGeneric
        (fun i : Fin n ↦ (simpleRootSubgroup R i).comap (φ : H →* _)) := by
  obtain ⟨c, hc⟩ := AddChar.ne_one_iff.1 h1
  rw [isGeneric_comp_subgroupComap_iff hU, toMonoidHom_adjacentContinuousChar, isRegularChar_def]
  exact fun i ↦ ⟨(a i)⁻¹ * c, by rwa [adjacentChar_transvection, Units.mul_inv_cancel_left]⟩

end Ring

variable {F : Type*} [Field F] {n : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] {φ : H →* GL (Fin (n + 1)) F}

/-- **The diagonal elements of `H` that fix a generic character are the central ones.** Let
`H → GLₙ₊₁(F)` be an injective homomorphism with range containing `Uₙ₊₁(F)`. An element of `H`
that is diagonal in `GLₙ₊₁(F)` fixes a generic character of the unitriangular subgroup exactly when
it is central. So the stabilizer of the character in the preimage of the diagonal subgroup is the
intersection of this preimage with the centre of `H`. -/
theorem smul_mk_eq_self_iff_mem_center (hφ : Function.Injective φ)
    (hU : upperUnitriangularGroup (Fin (n + 1)) F ≤ φ.range)
    {ϑ : (upperUnitriangularGroup (Fin (n + 1)) F).comap φ →ₜ* Circle}
    (hϑ : (SubgroupCharacter.mk _ ϑ).IsGeneric
      (fun i : Fin n ↦ (simpleRootSubgroup F i).comap φ))
    {g : H} {t : Fin (n + 1) → Fˣ} (hg : φ g = GeneralLinearGroup.diagonal t) :
    g • SubgroupCharacter.mk _ ϑ = SubgroupCharacter.mk _ ϑ ↔ g ∈ Subgroup.center H := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hn, h⟩ := SubgroupCharacter.smul_mk_eq_mk_iff.1 h
    have hroot (i : Fin n) : t i.succ = t i.castSucc := by
      by_contra hne
      obtain ⟨x, hx, hx1⟩ := SubgroupCharacter.isGeneric_def.1 hϑ i
      obtain ⟨c, hc⟩ := mem_simpleRootSubgroup_iff.1 (Subgroup.mem_comap.1 hx)
      -- `x` is the commutator of `g` with an element `y` of the same root subgroup
      set r : F := t i.castSucc * ((t i.succ)⁻¹ : Fˣ) with hr
      have hr1 : r - 1 ≠ 0 := fun h0 ↦ hne <| Units.ext <| by
        rw [sub_eq_zero, hr, Units.mul_inv_eq_one] at h0
        exact h0.symm
      have hmem := transvectionUnit_mem_upperUnitriangularGroup i.castSucc_lt_succ (c / (r - 1))
      obtain ⟨y, hy⟩ := hU hmem
      let y' : (upperUnitriangularGroup (Fin (n + 1)) F).comap φ :=
        ⟨y, Subgroup.mem_comap.2 (hy ▸ hmem)⟩
      have hxy : (⟨g * y' * g⁻¹, (Subgroup.mem_normalizer_iff.1 hn y').1 y'.property⟩ :
          (upperUnitriangularGroup (Fin (n + 1)) F).comap φ) = x * y' := by
        refine Subtype.ext (hφ ?_)
        simp only [Subgroup.coe_mul, map_mul, map_inv, hg, y', hy]
        rw [diagGL_mul_transvectionUnit_mul_inv, ← hc, ← transvectionUnit_add]
        congr 1
        rw [mul_right_comm, ← hr]
        field_simp
        ring
      have := h y'
      rw [hxy, map_mul, mul_eq_right] at this
      exact hx1 this
    have hconst (j : Fin (n + 1)) : t j = t 0 :=
      Fin.isConst_iff_eq_succ.2 (fun i ↦ (hroot i).symm) j 0
    have hcenter : φ g ∈ Subgroup.center (GL (Fin (n + 1)) F) := by
      rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar, hg]
      exact ⟨t 0, by simp [GeneralLinearGroup.coe_diagonal_apply, hconst]⟩
    exact Subgroup.comap_center_le_center hφ (Subgroup.mem_comap.2 hcenter)
  · refine SubgroupCharacter.smul_mk_eq_mk_iff.2 ⟨Subgroup.center_le_normalizer _ h, fun x ↦ ?_⟩
    exact congrArg ϑ (Subtype.ext (mul_inv_eq_of_eq_mul (Subgroup.mem_center_iff.1 h x).symm))

end SubgroupCharacter

namespace WhittakerDatum

open UpperUnitriangularGroup

section Ring

variable {R : Type*} [Ring R] {n : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H]

/-- The Whittaker data of `H`, for a homomorphism `φ : H → GLₙ₊₁(R)`, with respect to the preimages
of the upper-unitriangular group and of its simple root subgroups. -/
abbrev OfHom (φ : H →* GL (Fin (n + 1)) R) : Type _ :=
  WhittakerDatum ((upperUnitriangularGroup (Fin (n + 1)) R).comap φ)
    fun i : Fin n ↦ (simpleRootSubgroup R i).comap φ

variable [TopologicalSpace R] [IsTopologicalRing R] {φ : H →ₜ* GL (Fin (n + 1)) R}
  {ψ : AddChar R Circle}

/-- The Whittaker datum of `H` given by the character `u ↦ ψ (∑ᵢ aᵢ uᵢ,ᵢ₊₁)` with invertible
coefficients `a`. -/
noncomputable def ofCoeff (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hU : upperUnitriangularGroup (Fin (n + 1)) R ≤ (φ : H →* GL (Fin (n + 1)) R).range)
    (a : Fin n → Rˣ) : OfHom (φ : H →* GL (Fin (n + 1)) R) :=
  mk _ (SubgroupCharacter.isGeneric_adjacentContinuousChar_comp_subgroupComap hψ h1 hU a)

theorem ofCoeff_def (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hU : upperUnitriangularGroup (Fin (n + 1)) R ≤ (φ : H →* GL (Fin (n + 1)) R).range)
    (a : Fin n → Rˣ) : ofCoeff hψ h1 hU a =
      mk _ (SubgroupCharacter.isGeneric_adjacentContinuousChar_comp_subgroupComap hψ h1 hU a) :=
  (rfl)

end Ring

section CommRing

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ} {H : Type*}
  [Group H] [TopologicalSpace H] {φ : H →ₜ* GL (Fin (n + 1)) R} {ψ : AddChar R Circle}

/-- Conjugation by `g ∈ H` with `φ g` upper triangular carries the character with coefficients `a`
to the one with coefficients `b` exactly when `a / b` is the tuple of values of the simple roots
at `φ g`. -/
private theorem forall_conj_eq_iff (hψ : Continuous ψ) (hp : ψ.IsPrimitive)
    (hU : upperUnitriangularGroup (Fin (n + 1)) R ≤ (φ : H →* GL (Fin (n + 1)) R).range)
    {a b : Fin n → Rˣ} {g : H} (hg : φ g ∈ upperTriangularGroup (Fin (n + 1)) R)
    (hmem : ∀ x : (upperUnitriangularGroup (Fin (n + 1)) R).comap (φ : H →* _),
      g * x * g⁻¹ ∈ (upperUnitriangularGroup (Fin (n + 1)) R).comap (φ : H →* _)) :
    (∀ x : (upperUnitriangularGroup (Fin (n + 1)) R).comap (φ : H →* _),
      (adjacentContinuousChar hψ fun i ↦ (b i : R)).comp (φ.subgroupComap _) ⟨_, hmem x⟩ =
        (adjacentContinuousChar hψ fun i ↦ (a i : R)).comp (φ.subgroupComap _) x) ↔
      UpperTriangularGroup.simpleRootHom R n ⟨φ g, hg⟩ = a / b := by
  have hval (c : Fin n → R) (x : (upperUnitriangularGroup (Fin (n + 1)) R).comap (φ : H →* _)) :
      (adjacentContinuousChar hψ c).comp (φ.subgroupComap _) x =
        adjacentChar ψ c (φ.subgroupComap _ x) := by
    rw [ContinuousMonoidHom.coe_comp, Function.comp_apply, adjacentContinuousChar_apply]
  have hconj (x : (upperUnitriangularGroup (Fin (n + 1)) R).comap (φ : H →* _)) :
      adjacentChar ψ (fun i ↦ (b i : R)) (φ.subgroupComap _ ⟨_, hmem x⟩) =
        adjacentChar ψ (fun i ↦ (b i : R) *
          UpperTriangularGroup.simpleRootHom R n ⟨φ g, hg⟩ i) (φ.subgroupComap _ x) := by
    have hx := Subgroup.mem_comap.1 (hmem x)
    simp only [MonoidHom.coe_ofClass, map_mul, map_inv] at hx
    rw [← adjacentChar_conj ψ _ ⟨φ g, hg⟩ _
      (by simpa only [ContinuousMonoidHom.subgroupComap_apply_coe] using hx)]
    refine congrArg (adjacentChar ψ _) (Subtype.ext ?_)
    simp only [ContinuousMonoidHom.subgroupComap_apply_coe, map_mul, map_inv]
  have hsurj := ContinuousMonoidHom.subgroupComap_surjective_iff.2 hU
  simp only [hval, hconj]
  rw [← hsurj.forall (p := fun u ↦ adjacentChar ψ _ u = adjacentChar ψ _ u), ← DFunLike.ext_iff,
    (adjacentChar_injective hp).eq_iff, eq_div_iff_mul_eq'', funext_iff, funext_iff]
  simp only [Pi.mul_apply, Units.ext_iff, Units.val_mul]

/-- Two tuples of coefficients define the same Whittaker datum of `H` exactly when they differ by
the values of the simple roots at an upper-triangular element of `H`. -/
theorem ofCoeff_eq_ofCoeff_iff [IsTopologicalGroup H] (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hp : ψ.IsPrimitive)
    (hU : upperUnitriangularGroup (Fin (n + 1)) R ≤ (φ : H →* GL (Fin (n + 1)) R).range)
    {a b : Fin n → Rˣ} : ofCoeff hψ h1 hU a = ofCoeff hψ h1 hU b ↔
      a / b ∈ (φ : H →* GL (Fin (n + 1)) R).range.simpleRootValues := by
  have hnorm : Subgroup.normalizer
      ((upperUnitriangularGroup (Fin (n + 1)) R).comap (φ : H →* _) : Set H) =
      (upperTriangularGroup (Fin (n + 1)) R).comap (φ : H →* _) := by
    rw [← Subgroup.comap_normalizer_eq_of_le_range hU, normalizer_upperUnitriangularGroup]
  rw [ofCoeff, ofCoeff, mk_eq_mk_iff, Subgroup.mem_simpleRootValues_iff]
  constructor
  · rintro ⟨g, hg, h⟩
    have hg' : φ g ∈ upperTriangularGroup (Fin (n + 1)) R := by
      rwa [hnorm, Subgroup.mem_comap, MonoidHom.coe_ofClass] at hg
    exact ⟨⟨φ g, hg'⟩, ⟨g, rfl⟩, (forall_conj_eq_iff hψ hp hU hg' _).1 h⟩
  · rintro ⟨⟨_, hg'⟩, ⟨g, rfl⟩, h⟩
    have hg : g ∈ Subgroup.normalizer
        ((upperUnitriangularGroup (Fin (n + 1)) R).comap (φ : H →* _) : Set H) := by
      rwa [hnorm, Subgroup.mem_comap]
    exact ⟨g, hg, (forall_conj_eq_iff hψ hp hU hg' _).2 h⟩

end CommRing

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {n : ℕ} {H : Type*}
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {φ : H →ₜ* GL (Fin (n + 1)) F}

/-- If every continuous unitary character of `D` is a shift of `ψ`, every Whittaker datum of `H`
is given by coefficients. -/
theorem ofCoeff_surjective {D : Type*} [DivisionRing D] [TopologicalSpace D] [IsTopologicalRing D]
    {φ : H →ₜ* GL (Fin (n + 1)) D} {ψ : AddChar D Circle} (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hsurj : ∀ χ : AddChar D Circle, Continuous χ → ∃ a, χ = ψ.mulShift a)
    (hφ : IsInducing φ)
    (hU : upperUnitriangularGroup (Fin (n + 1)) D ≤ (φ : H →* GL (Fin (n + 1)) D).range) :
    Function.Surjective (ofCoeff (φ := φ) hψ h1 hU) := by
  intro w
  obtain ⟨ϑ, hϑ, rfl⟩ := exists_eq_mk w
  obtain ⟨χ, rfl⟩ := ContinuousMonoidHom.exists_eq_comp_subgroupComap hφ hU ϑ
  obtain ⟨a, rfl⟩ := exists_eq_adjacentContinuousChar hψ hsurj χ
  have ha := (SubgroupCharacter.isGeneric_comp_subgroupComap_iff hU).1 hϑ
  rw [toMonoidHom_adjacentContinuousChar, isRegularChar_def] at ha
  have ha0 (i : Fin n) : a i ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := ha i
    rw [adjacentChar_transvection, h0, zero_mul, AddChar.map_zero_eq_one] at hc
    exact hc rfl
  exact ⟨fun i ↦ Units.mk0 (a i) (ha0 i), by simp only [ofCoeff_def, Units.val_mk0]⟩

variable {ψ : AddChar F Circle}

/-- **Whittaker data of a group between `Uₙ₊₁(F)` and `GLₙ₊₁(F)`.** Let `H → GLₙ₊₁(F)` be a
topology-inducing homomorphism, such as an embedding, with range containing `Uₙ₊₁(F)`, and let `ψ`
be a nontrivial continuous unitary character of `F` of which all others are shifts. Then the
Whittaker data of `H` are the quotient of `(Fˣ)ⁿ` by the values of the simple roots on the
upper-triangular elements of `H`. -/
noncomputable def equivOfIsInducing (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hsurj : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a)
    (hφ : IsInducing φ)
    (hU : upperUnitriangularGroup (Fin (n + 1)) F ≤ (φ : H →* GL (Fin (n + 1)) F).range) :
    ((Fin n → Fˣ) ⧸ (φ : H →* GL (Fin (n + 1)) F).range.simpleRootValues) ≃
      OfHom (φ : H →* GL (Fin (n + 1)) F) :=
  (Quotient.congrRight (r' := Setoid.ker (ofCoeff hψ h1 hU)) fun a b ↦ by
    rw [QuotientGroup.leftRel_apply, Setoid.ker_def,
      ofCoeff_eq_ofCoeff_iff hψ h1 (.of_ne_one h1),
      ← Subgroup.div_mem_comm_iff, div_eq_inv_mul]).trans
    (Setoid.quotientKerEquivOfSurjective _ (ofCoeff_surjective hψ h1 hsurj hφ hU))

@[simp]
theorem equivOfIsInducing_mk (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hsurj : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a)
    (hφ : IsInducing φ)
    (hU : upperUnitriangularGroup (Fin (n + 1)) F ≤ (φ : H →* GL (Fin (n + 1)) F).range)
    (a : Fin n → Fˣ) :
    equivOfIsInducing hψ h1 hsurj hφ hU a = ofCoeff hψ h1 hU a :=
  (rfl)

end WhittakerDatum

end TauCeti
