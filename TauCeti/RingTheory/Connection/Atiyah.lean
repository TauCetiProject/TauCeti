/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Basic
public import TauCeti.RingTheory.Derivation.DifferentialOperator.PrincipalParts.Atiyah

/-!
# Connections as splittings of the Atiyah sequence

Let `A` be a commutative algebra over a commutative ring `R` and `M` an `A`-module. The Atiyah
sequence

`0 → M ⊗[A] Ω[A⁄R] → P¹(M) → M → 0`

of `TauCeti.RingTheory.Derivation.DifferentialOperator.PrincipalParts.Atiyah` is exact, but it
splits over `A` only when `M` has a connection. This file proves that its `A`-linear splittings are
the same thing as the connections on `M` relative to the universal derivation. In terms of the
universal first-order operator `jet 1 : M → P¹(M)`, which is an `R`-linear section of the jet
projection, a connection `∇` corresponds to the `A`-linear section `σ` with

`∇ m = jet 1 m - σ m`,

the right-hand side being read in `M ⊗[A] Ω[A⁄R]`. Equivalently, `∇` is a differential operator of
order at most `1` whose symbol is the identity, and the `A`-linear map `P¹(M) → M ⊗[A] Ω[A⁄R]` that
it induces is the retraction complementary to `σ`.

In particular the Atiyah sequence of a projective module splits, since projective modules have
connections (`TauCeti.ModuleConnection.instNonemptyOfProjective`).

## Main definitions

* `TauCeti.ModuleConnection.toSection`, `TauCeti.ModuleConnection.ofSection`: the two directions of
  the correspondence.
* `TauCeti.ModuleConnection.equivSection`: the bijection between connections and `A`-linear
  sections of the jet projection.
* `TauCeti.ModuleConnection.equivRetraction`: the bijection between connections and `A`-linear
  retractions of the inclusion of the one-forms.

## Main results

* `TauCeti.ModuleConnection.toLinearMap_mem_differentialOperators_one` and
  `TauCeti.ModuleConnection.toRetraction_comp_ofTensorKaehler`: a connection is an operator of
  order at most `1` with symbol the identity.
* `TauCeti.ModuleConnection.toSection_counit_add_ofTensorKaehler_toRetraction`: the section and
  the retraction attached to a connection split `P¹(M)`.
* `TauCeti.ModuleConnection.isHorizontal_iff_map_comp_toSection`: horizontal maps are the maps that
  intertwine the sections.
* `TauCeti.ModuleConnection.isHorizontal_iff_toRetraction_comp_map`: horizontal maps are also the
  maps that intertwine the retractions.
* `TauCeti.ModuleConnection.nonempty_iff_exists_section`,
  `TauCeti.ModuleConnection.nonempty_iff_exists_retraction`: a connection exists if and only if
  the Atiyah sequence splits (via a section or a retraction).

## References

* M. F. Atiyah, *Complex analytic connections in fibre bundles*, Trans. Amer. Math. Soc. **85**
  (1957), 181–207, §4.
* P. Deligne, *Équations différentielles à points singuliers réguliers*, Lecture Notes in
  Mathematics 163, Springer (1970), Chapter I, §2.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.ModuleConnection

open PrincipalParts

/-! ### Connections as first-order operators -/

/-- A connection is a differential operator of order at most `1`: its commutator with `a` is
`m ↦ m ⊗ d a`. -/
theorem toLinearMap_mem_differentialOperators_one {R A M Ω : Type*} [CommSemiring R]
    [CommSemiring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommMonoid Ω] [Module A Ω] [Module R Ω] {d : Derivation R A Ω}
    (c : ModuleConnection d M) :
    c.toLinearMap ∈ differentialOperators R A M (M ⊗[A] Ω) 1 := by
  refine mem_differentialOperators_succ_iff.2 fun a ↦ mem_differentialOperators_zero_iff.2
    fun b m ↦ ?_
  simp [TensorProduct.smul_tmul']

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- The `A`-linear map `P¹(M) → M ⊗[A] Ω[A⁄R]` through which a connection, as a first-order
operator, factors. It is a retraction of the inclusion of the Atiyah sequence
(`toRetraction_comp_ofTensorKaehler`). -/
def toRetraction (c : ModuleConnection (KaehlerDifferential.D R A) M) :
    PrincipalParts R A M 1 →ₗ[A] M ⊗[A] Ω[A⁄R] :=
  lift ⟨c.toLinearMap, c.toLinearMap_mem_differentialOperators_one⟩

@[simp]
theorem toRetraction_jet (c : ModuleConnection (KaehlerDifferential.D R A) M) (m : M) :
    c.toRetraction (jet R A M 1 m) = c m := by
  simp [toRetraction]

/-- The value at `z` of the `A`-linear retraction attached to a connection differs from that of the
canonical `R`-linear one, `toTensorKaehler`, by the connection applied to `counit R A M 1 z`. -/
theorem toRetraction_apply (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (z : PrincipalParts R A M 1) :
    c.toRetraction z = toTensorKaehler R A M z + c (counit R A M 1 z) := by
  induction z using PrincipalParts.induction_on with
  | smul_jet a m => simp
  | add y z hy hz => simp only [map_add, hy, hz]; abel

@[simp]
theorem toRetraction_ofTensorKaehler (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (t : M ⊗[A] Ω[A⁄R]) : c.toRetraction (ofTensorKaehler R A M t) = t := by
  simp [toRetraction_apply]

/-- The symbol of a connection is the identity. -/
theorem toRetraction_comp_ofTensorKaehler
    (c : ModuleConnection (KaehlerDifferential.D R A) M) :
    c.toRetraction ∘ₗ ofTensorKaehler R A M = LinearMap.id :=
  LinearMap.ext c.toRetraction_ofTensorKaehler

/-- The connection `m ↦ ρ (jet 1 m)` attached to an `A`-linear retraction `ρ` of the inclusion of
the Atiyah sequence. -/
def ofRetraction (ρ : PrincipalParts R A M 1 →ₗ[A] M ⊗[A] Ω[A⁄R])
    (hρ : ρ ∘ₗ ofTensorKaehler R A M = LinearMap.id) :
    ModuleConnection (KaehlerDifferential.D R A) M where
  toAddMonoidHom := ρ.toAddMonoidHom.comp (jet R A M 1).toAddMonoidHom
  leibniz' a m := by
    have h := congr($hρ (m ⊗ₜ[A] KaehlerDifferential.D R A a))
    rw [LinearMap.comp_apply, ofTensorKaehler_tmul_D, map_sub, LinearMap.map_smul ρ,
      sub_eq_iff_eq_add'] at h
    simpa using h

@[simp]
theorem ofRetraction_apply (ρ : PrincipalParts R A M 1 →ₗ[A] M ⊗[A] Ω[A⁄R])
    (hρ : ρ ∘ₗ ofTensorKaehler R A M = LinearMap.id) (m : M) :
    ofRetraction ρ hρ m = ρ (jet R A M 1 m) := (rfl)

@[simp]
theorem ofRetraction_toRetraction (c : ModuleConnection (KaehlerDifferential.D R A) M) :
    ofRetraction c.toRetraction c.toRetraction_comp_ofTensorKaehler = c := by
  ext m
  simp

@[simp]
theorem toRetraction_ofRetraction (ρ : PrincipalParts R A M 1 →ₗ[A] M ⊗[A] Ω[A⁄R])
    (hρ : ρ ∘ₗ ofTensorKaehler R A M = LinearMap.id) : (ofRetraction ρ hρ).toRetraction = ρ :=
  PrincipalParts.hom_ext fun m ↦ by simp

variable (R A M) in
/-- Connections on `M` are the first-order operators `M → M ⊗[A] Ω[A⁄R]` whose symbol is the
identity, that is, the `A`-linear retractions of the inclusion of the Atiyah sequence. -/
def equivRetraction : ModuleConnection (KaehlerDifferential.D R A) M ≃
    {ρ : PrincipalParts R A M 1 →ₗ[A] M ⊗[A] Ω[A⁄R] //
      ρ ∘ₗ ofTensorKaehler R A M = LinearMap.id} where
  toFun c := ⟨c.toRetraction, c.toRetraction_comp_ofTensorKaehler⟩
  invFun ρ := ofRetraction ρ.val ρ.property
  left_inv := ofRetraction_toRetraction
  right_inv ρ := Subtype.ext (toRetraction_ofRetraction ρ.val ρ.property)

@[simp]
theorem coe_equivRetraction_apply (c : ModuleConnection (KaehlerDifferential.D R A) M) :
    (equivRetraction R A M c : PrincipalParts R A M 1 →ₗ[A] M ⊗[A] Ω[A⁄R]) = c.toRetraction :=
  (rfl)

@[simp]
theorem equivRetraction_symm_apply (ρ : {ρ : PrincipalParts R A M 1 →ₗ[A] M ⊗[A] Ω[A⁄R] //
    ρ ∘ₗ ofTensorKaehler R A M = LinearMap.id}) :
    (equivRetraction R A M).symm ρ = ofRetraction ρ.val ρ.property := (rfl)

/-! ### Connections as sections of the jet projection -/

/-- The `A`-linear section `m ↦ jet 1 m - ofTensorKaehler (∇ m)` of the jet projection `P¹(M) → M`
attached to a connection `∇`. -/
def toSection (c : ModuleConnection (KaehlerDifferential.D R A) M) :
    M →ₗ[A] PrincipalParts R A M 1 where
  toFun m := jet R A M 1 m - ofTensorKaehler R A M (c m)
  map_add' m n := by simp only [map_add]; abel
  map_smul' a m := by
    simp only [leibniz, map_add, map_smul, ofTensorKaehler_tmul_D, RingHom.id_apply, smul_sub]
    abel

theorem toSection_apply (c : ModuleConnection (KaehlerDifferential.D R A) M) (m : M) :
    c.toSection m = jet R A M 1 m - ofTensorKaehler R A M (c m) := (rfl)

@[simp]
theorem counit_toSection (c : ModuleConnection (KaehlerDifferential.D R A) M) (m : M) :
    counit R A M 1 (c.toSection m) = m := by
  simp [toSection_apply]

@[simp]
theorem toTensorKaehler_toSection (c : ModuleConnection (KaehlerDifferential.D R A) M) (m : M) :
    toTensorKaehler R A M (c.toSection m) = -c m := by
  simp [toSection_apply]

theorem counit_comp_toSection (c : ModuleConnection (KaehlerDifferential.D R A) M) :
    counit R A M 1 ∘ₗ c.toSection = LinearMap.id :=
  LinearMap.ext c.counit_toSection

/-- The connection attached to an `A`-linear section `σ` of the jet projection `P¹(M) → M`. Its
value at `m` is the `M`-valued one-form whose image under `ofTensorKaehler` is `jet 1 m - σ m`
(`ofTensorKaehler_ofSection`); `toTensorKaehler` reads it off. -/
def ofSection (σ : M →ₗ[A] PrincipalParts R A M 1) (hσ : counit R A M 1 ∘ₗ σ = LinearMap.id) :
    ModuleConnection (KaehlerDifferential.D R A) M where
  toAddMonoidHom := -((toTensorKaehler R A M).toAddMonoidHom.comp σ.toAddMonoidHom)
  leibniz' a m := by
    have hm : counit R A M 1 (σ m) = m := congr($hσ m)
    simp [toTensorKaehler_smul, hm, add_comm, sub_eq_add_neg]

@[simp]
theorem ofSection_apply (σ : M →ₗ[A] PrincipalParts R A M 1)
    (hσ : counit R A M 1 ∘ₗ σ = LinearMap.id) (m : M) :
    ofSection σ hσ m = -toTensorKaehler R A M (σ m) := (rfl)

/-- The defining property of `ofSection`: the inclusion of the one-forms takes the value of the
connection at `m` to the difference of the jet of `m` and the value of the section at `m`. -/
theorem ofTensorKaehler_ofSection (σ : M →ₗ[A] PrincipalParts R A M 1)
    (hσ : counit R A M 1 ∘ₗ σ = LinearMap.id) (m : M) :
    ofTensorKaehler R A M (ofSection σ hσ m) = jet R A M 1 m - σ m := by
  have hm : counit R A M 1 (σ m) = m := congr($hσ m)
  have h := jet_counit_add_ofTensorKaehler_toTensorKaehler (σ m)
  rw [hm] at h
  rw [ofSection_apply, map_neg, ← h]
  simp

@[simp]
theorem ofSection_toSection (c : ModuleConnection (KaehlerDifferential.D R A) M) :
    ofSection c.toSection c.counit_comp_toSection = c := by
  ext m
  simp

@[simp]
theorem toSection_ofSection (σ : M →ₗ[A] PrincipalParts R A M 1)
    (hσ : counit R A M 1 ∘ₗ σ = LinearMap.id) : (ofSection σ hσ).toSection = σ := by
  ext m
  rw [toSection_apply, ofTensorKaehler_ofSection, sub_sub_cancel]

variable (R A M) in
/-- **The splitting criterion.** Connections on `M` are the `A`-linear splittings of the jet
projection `P¹(M) → M` of the Atiyah sequence. The connection `∇` and the section `σ` determine each
other by `ofTensorKaehler (∇ m) = jet 1 m - σ m`. -/
def equivSection : ModuleConnection (KaehlerDifferential.D R A) M ≃
    {σ : M →ₗ[A] PrincipalParts R A M 1 // counit R A M 1 ∘ₗ σ = LinearMap.id} where
  toFun c := ⟨c.toSection, c.counit_comp_toSection⟩
  invFun σ := ofSection σ.val σ.property
  left_inv := ofSection_toSection
  right_inv σ := Subtype.ext (toSection_ofSection σ.val σ.property)

@[simp]
theorem coe_equivSection_apply (c : ModuleConnection (KaehlerDifferential.D R A) M) :
    (equivSection R A M c : M →ₗ[A] PrincipalParts R A M 1) = c.toSection := (rfl)

@[simp]
theorem equivSection_symm_apply
    (σ : {σ : M →ₗ[A] PrincipalParts R A M 1 // counit R A M 1 ∘ₗ σ = LinearMap.id}) :
    (equivSection R A M).symm σ = ofSection σ.val σ.property := (rfl)

/-- The retraction attached to a connection vanishes on the image of the section attached to it. -/
@[simp]
theorem toRetraction_toSection (c : ModuleConnection (KaehlerDifferential.D R A) M) (m : M) :
    c.toRetraction (c.toSection m) = 0 := by
  simp [toRetraction_apply]

theorem toRetraction_comp_toSection (c : ModuleConnection (KaehlerDifferential.D R A) M) :
    c.toRetraction ∘ₗ c.toSection = 0 :=
  LinearMap.ext c.toRetraction_toSection

/-- The splitting of `P¹(M)` attached to a connection: the endomorphisms `toSection ∘ counit` and
`ofTensorKaehler ∘ toRetraction` of `P¹(M)` sum to the identity. -/
theorem toSection_counit_add_ofTensorKaehler_toRetraction
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (z : PrincipalParts R A M 1) :
    c.toSection (counit R A M 1 z) + ofTensorKaehler R A M (c.toRetraction z) = z := by
  rw [toSection_apply, toRetraction_apply, map_add, sub_add_add_cancel,
    jet_counit_add_ofTensorKaehler_toTensorKaehler]

/-- The image of the section attached to a connection is the kernel of the retraction attached to
it. -/
theorem range_toSection (c : ModuleConnection (KaehlerDifferential.D R A) M) :
    LinearMap.range c.toSection = LinearMap.ker c.toRetraction := by
  refine le_antisymm ?_ fun z hz ↦ ⟨counit R A M 1 z, ?_⟩
  · rintro _ ⟨m, rfl⟩
    simp
  · simpa [LinearMap.mem_ker.1 hz] using c.toSection_counit_add_ofTensorKaehler_toRetraction z

/-- An `A`-linear map is horizontal exactly when it intertwines the two sections of the jet
projections. -/
theorem isHorizontal_iff_map_comp_toSection {c : ModuleConnection (KaehlerDifferential.D R A) M}
    {c' : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N} :
    c.IsHorizontal c' f ↔ map R f 1 ∘ₗ c.toSection = c'.toSection ∘ₗ f := by
  simp [isHorizontal_iff, LinearMap.ext_iff, toSection_apply, ofTensorKaehler_injective.eq_iff,
    eq_comm]

/-- The section attached to the connection `d` on `A` is `a ↦ a • jet 1 1`. -/
theorem toSection_moduleConnection (a : A) :
    (KaehlerDifferential.D R A).moduleConnection.toSection a = a • jet R A A 1 1 := by
  simp [toSection_apply]

/-! ### Existence of connections -/

/-- A module has a connection exactly when the jet projection of its Atiyah sequence splits. -/
theorem nonempty_iff_exists_section :
    Nonempty (ModuleConnection (KaehlerDifferential.D R A) M) ↔
      ∃ σ : M →ₗ[A] PrincipalParts R A M 1, counit R A M 1 ∘ₗ σ = LinearMap.id := by
  rw [(equivSection R A M).nonempty_congr, nonempty_subtype]

/-- An `A`-linear map is horizontal exactly when it intertwines the two retractions of the
inclusion of one-forms. -/
theorem isHorizontal_iff_toRetraction_comp_map {c : ModuleConnection (KaehlerDifferential.D R A) M}
    {c' : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N} :
    c.IsHorizontal c' f ↔ c'.toRetraction ∘ₗ map R f 1 = f.rTensor Ω[A⁄R] ∘ₗ c.toRetraction := by
  refine ⟨fun hf ↦ ?_, fun h ↦ ?_⟩
  · rw [isHorizontal_iff_map_comp_toSection] at hf
    refine LinearMap.ext fun z ↦ ?_
    have h1 := c.toSection_counit_add_ofTensorKaehler_toRetraction z
    have hsec : map R f 1 (c.toSection (counit R A M 1 z)) =
        c'.toSection (f (counit R A M 1 z)) := LinearMap.congr_fun hf (counit R A M 1 z)
    have hof : map R f 1 (ofTensorKaehler R A M (c.toRetraction z)) =
        ofTensorKaehler R A N (f.rTensor Ω[A⁄R] (c.toRetraction z)) := by
      simp [map_ofTensorKaehler]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← h1, map_add, hsec, hof, map_add,
      c'.toRetraction_toSection, zero_add, c'.toRetraction_ofTensorKaehler, map_add,
      c.toRetraction_toSection, zero_add, c.toRetraction_ofTensorKaehler]
  · rw [isHorizontal_iff_map_comp_toSection]
    ext m
    have h1 := c'.toSection_counit_add_ofTensorKaehler_toRetraction (map R f 1 (c.toSection m))
    have hcounit : counit R A N 1 (map R f 1 (c.toSection m)) = f m := by
      rw [← LinearMap.comp_apply, counit_comp_map, LinearMap.comp_apply, c.counit_toSection]
    have hret : c'.toRetraction (map R f 1 (c.toSection m)) = 0 := by
      rw [← LinearMap.comp_apply, h, LinearMap.comp_apply, c.toRetraction_toSection, map_zero]
    rw [hcounit, hret, map_zero, add_zero] at h1
    exact h1.symm

/-- A module has a connection exactly when the inclusion of one-forms into `P¹(M)` admits an
`A`-linear retraction. -/
theorem nonempty_iff_exists_retraction :
    Nonempty (ModuleConnection (KaehlerDifferential.D R A) M) ↔
      ∃ ρ : PrincipalParts R A M 1 →ₗ[A] M ⊗[A] Ω[A⁄R],
        ρ ∘ₗ ofTensorKaehler R A M = LinearMap.id := by
  rw [(equivRetraction R A M).nonempty_congr, nonempty_subtype]

end TauCeti.ModuleConnection
