/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Flat
public import TauCeti.RingTheory.Connection.Higgs

/-!
# The graded Higgs field along a derivation

Let `c` be a connection on an `A`-module `M` and `F` a filtration of `M` by submodules satisfying
Griffiths transversality. For a linear functional `φ` on the one-forms, the contracted operator
`c.contract φ` maps `F (j + 1)` to `F j`. On graded pieces it is `A`-linear and gives the
component `gr^(j+1) M → gr^j M` of the graded Higgs field along `φ`.

If `c` is flat, the components of the graded Higgs field along any two derivations commute. This is
the integrability `θ ∧ θ = 0` of the graded Higgs field, evaluated on pairs of derivations.

## Main definitions

* `TauCeti.ModuleConnection.grHiggsContract`: the graded Higgs field along a functional.

## Main results

* `TauCeti.ModuleConnection.mapQ_tensorComponent_grHiggs`: it is the contraction of
  `TauCeti.ModuleConnection.grHiggs`.
* `TauCeti.ModuleConnection.grHiggsContract_comm`: its components along two functionals commute if
  the commutator of the contracted operators maps `F (j + 1)` to `F j`.
* `TauCeti.ModuleConnection.IsFlat.grHiggsContract_comm`: for a flat connection its components along
  two derivations commute.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), Proposition 1.4.1.7.
-/

public section

namespace TauCeti.ModuleConnection

variable {R A Ω M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M] {d : Derivation R A Ω}
  {c : ModuleConnection d M} {F : ℤ → Submodule A M}

/-- Contractions of a Griffiths-transversal connection lower the filtration degree by one. -/
theorem IsGriffithsTransversal.contract_mem (hc : c.IsGriffithsTransversal F) (φ : Ω →ₗ[A] A)
    {i j : ℤ} (hij : j + 1 = i) {m : M} (hm : m ∈ F i) : c.contract φ m ∈ F j := by
  obtain ⟨z, hz⟩ := (isGriffithsTransversal_iff c F).mp hc i m hm
  obtain rfl : i - 1 = j := by lia
  rw [contract_apply, ← hz, LinearMap.tensorComponent_rTensor]
  exact Submodule.coe_mem _

/-- The graded Higgs field along one functional, before bundling its linearity. -/
private noncomputable def grHiggsContractAux (hc : c.IsGriffithsTransversal F) {i j : ℤ}
    (hij : j + 1 = i) (φ : Ω →ₗ[A] A) :
    (F i ⧸ (F (i + 1)).comap (F i).subtype) →ₗ[A] F j ⧸ (F (j + 1)).comap (F j).subtype :=
  ((F (i + 1)).comap (F i).subtype).liftQ
    { toFun m := Submodule.Quotient.mk ⟨c.contract φ m, hc.contract_mem φ hij m.property⟩
      map_add' m n := by
        rw [← Submodule.Quotient.mk_add]
        exact congrArg _ (Subtype.ext (map_add _ _ _))
      map_smul' a m := by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
        simpa [hij] using (F i).smul_mem (φ (d a)) m.property }
    fun m hm ↦ (Submodule.Quotient.mk_eq_zero _).mpr <|
      hc.contract_mem φ (congrArg (· + 1) hij) hm

private lemma grHiggsContractAux_mk (hc : c.IsGriffithsTransversal F) {i j : ℤ} (hij : j + 1 = i)
    (φ : Ω →ₗ[A] A) (m : F i) :
    grHiggsContractAux hc hij φ (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk ⟨c.contract φ m, hc.contract_mem φ hij m.property⟩ :=
  rfl

/-- **The graded Higgs field along a functional** `φ` on the one-forms: the `A`-linear map
`F i / F (i + 1) → F j / F (j + 1)`, for `i = j + 1`, induced by `c.contract φ`. It is `A`-linear
in `φ`. -/
noncomputable def grHiggsContract (hc : c.IsGriffithsTransversal F) {i j : ℤ} (hij : j + 1 = i) :
    (Ω →ₗ[A] A) →ₗ[A]
      (F i ⧸ (F (i + 1)).comap (F i).subtype) →ₗ[A] F j ⧸ (F (j + 1)).comap (F j).subtype where
  toFun := grHiggsContractAux hc hij
  map_add' φ ψ := by
    ext m
    simp [grHiggsContractAux_mk, ← Submodule.Quotient.mk_add]
  map_smul' a φ := by
    ext m
    simp [grHiggsContractAux_mk, ← Submodule.Quotient.mk_smul]

/-- The graded Higgs field along `φ` sends the class of `m` to the class of `c.contract φ m`. -/
@[simp]
theorem grHiggsContract_mk (hc : c.IsGriffithsTransversal F) {i j : ℤ} (hij : j + 1 = i)
    (φ : Ω →ₗ[A] A) (m : F i) :
    grHiggsContract hc hij φ (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk ⟨c.contract φ m, hc.contract_mem φ hij m.property⟩ :=
  (rfl)

/-- The graded Higgs field along `φ` is the contraction of the graded Higgs field with `φ`, after
the map from `F j / F (j + 1)` to `M / F (j + 1)`. -/
theorem mapQ_tensorComponent_grHiggs (hc : c.IsGriffithsTransversal F) {i j : ℤ}
    (hij : j + 1 = i) (φ : Ω →ₗ[A] A) (x : F i ⧸ (F (i + 1)).comap (F i).subtype) :
    Submodule.mapQ _ (F (j + 1)) (LinearMap.tensorComponent φ)
        (by subst hij; rintro _ ⟨z, rfl⟩; simp [LinearMap.tensorComponent_rTensor])
        (c.grHiggs hc i x) =
      Submodule.mapQ _ (F (j + 1)) (F j).subtype le_rfl (grHiggsContract hc hij φ x) := by
  subst hij
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp [contract_apply]

/-- The components of the graded Higgs field along two functionals commute if the commutator of the
contracted operators maps `F (j + 1)` to `F j`. -/
theorem grHiggsContract_comm (hc : c.IsGriffithsTransversal F) {i j k : ℤ} (hij : j + 1 = i)
    (hjk : k + 1 = j) (φ ψ : Ω →ₗ[A] A)
    (h : ∀ m ∈ F i, c.contract φ (c.contract ψ m) - c.contract ψ (c.contract φ m) ∈ F j)
    (x : F i ⧸ (F (i + 1)).comap (F i).subtype) :
    grHiggsContract hc hjk φ (grHiggsContract hc hij ψ x) =
      grHiggsContract hc hjk ψ (grHiggsContract hc hij φ x) := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [grHiggsContract_mk]
  rw [Submodule.Quotient.eq]
  simpa [hjk] using h m m.property

/-- **Integrability of the graded Higgs field.** For a flat connection, the components of the
graded Higgs field along two derivations commute. -/
theorem IsFlat.grHiggsContract_comm {c : ModuleConnection (KaehlerDifferential.D R A) M}
    (hf : c.IsFlat) (hc : c.IsGriffithsTransversal F) {i j k : ℤ} (hij : j + 1 = i)
    (hjk : k + 1 = j) (D E : Derivation R A A) (x : F i ⧸ (F (i + 1)).comap (F i).subtype) :
    grHiggsContract hc hjk D.liftKaehlerDifferential
        (grHiggsContract hc hij E.liftKaehlerDifferential x) =
      grHiggsContract hc hjk E.liftKaehlerDifferential
        (grHiggsContract hc hij D.liftKaehlerDifferential x) := by
  refine ModuleConnection.grHiggsContract_comm hc hij hjk _ _ (fun m hm ↦ ?_) x
  have h := LinearMap.congr_fun (hf.evalDerivation_lie D E) m
  simp only [evalDerivation_eq_contract, Ring.lie_def, LinearMap.sub_apply,
    mul_apply_eq_comp] at h
  rw [← h]
  exact hc.contract_mem _ hij hm

/-- The graded Higgs component along `φ` vanishes if and only if `c.contract φ` preserves `F i`. -/
theorem grHiggsContract_eq_zero_iff (hc : c.IsGriffithsTransversal F) {i j : ℤ} (hij : j + 1 = i)
    (φ : Ω →ₗ[A] A) :
    grHiggsContract hc hij φ = 0 ↔ ∀ m ∈ F i, c.contract φ m ∈ F i := by
  subst hij
  simp only [LinearMap.ext_iff, Submodule.Quotient.forall, grHiggsContract_mk,
    LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.coe_subtype, Subtype.forall]

/-- Linear-map composition form of `grHiggsContract_comm`. -/
theorem grHiggsContract_comp_eq (hc : c.IsGriffithsTransversal F) {i j k : ℤ} (hij : j + 1 = i)
    (hjk : k + 1 = j) (φ ψ : Ω →ₗ[A] A)
    (h : ∀ m ∈ F i, c.contract φ (c.contract ψ m) - c.contract ψ (c.contract φ m) ∈ F j) :
    (grHiggsContract hc hjk φ).comp (grHiggsContract hc hij ψ) =
      (grHiggsContract hc hjk ψ).comp (grHiggsContract hc hij φ) :=
  LinearMap.ext (grHiggsContract_comm hc hij hjk φ ψ h)

/-- Linear-map composition form of `IsFlat.grHiggsContract_comm`: for a flat connection, the
graded Higgs operators along any two derivations commute as linear maps. -/
theorem IsFlat.grHiggsContract_comp {c : ModuleConnection (KaehlerDifferential.D R A) M}
    (hf : c.IsFlat) (hc : c.IsGriffithsTransversal F) {i j k : ℤ} (hij : j + 1 = i)
    (hjk : k + 1 = j) (D E : Derivation R A A) :
    (grHiggsContract hc hjk D.liftKaehlerDifferential).comp
        (grHiggsContract hc hij E.liftKaehlerDifferential) =
      (grHiggsContract hc hjk E.liftKaehlerDifferential).comp
        (grHiggsContract hc hij D.liftKaehlerDifferential) :=
  LinearMap.ext (hf.grHiggsContract_comm hc hij hjk D E)

end TauCeti.ModuleConnection
