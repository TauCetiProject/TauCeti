/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.GroupTheory.WildInertialParameter.EnhancementGroup.Restriction
public import TauCeti.RepresentationTheory.Langlands.AdmissibleParameter.WildRestriction
import TauCeti.RepresentationTheory.Irreducible

/-!
# Enhanced Langlands parameters and extended wild inertial parameters

Let `G(k) ⋊ W` be an L-group, for instance of a reductive group over a nonarchimedean local field
with Weil group `W`, with inertia group `I` and wild inertia group `P`. An *enhanced parameter*
`(φ, χ)` is an admissible parameter `φ` with an irreducible representation `χ` of its enhancement
group `S_φ`.

Let `ρ` be the restriction of `φ` to `P`. If `W` has trivial centre, as the Weil group of a
nonarchimedean local field does (`TauCeti.ClassFieldTheory.center_weilGroup_eq_bot`), there is a
homomorphism `S_ρ →* S_φ` from the wild enhancement group of `ρ`
(`TauCeti.WildInertialParameter.toEnhancementGroup`). An *extended wild parameter* `(ρ, χ_ρ)` is a
wild inertial parameter `ρ` with a representation `χ_ρ` of `S_ρ` obtained in this way from an
enhancement of some admissible extension `φ` of `ρ`. In general not every representation of `S_ρ`
is allowed: for example, if `S_φ` is trivial for every admissible extension `φ` of `ρ`, then
`χ_ρ` is trivial, even if `S_ρ` is not.

The kernel of the projection to `W`, which is `G(k)`, conjugates both kinds of pairs. For complex
coefficients the sets of conjugacy classes are called `Lang(G)` and `Wild(G)`. Restriction to wild
inertia is compatible with conjugation, so it gives a map `Lang(G) → Wild(G)`, and forgetting the
representation gives a commutative square

`Lang(G)             →  Wild(G)`
`   ↓                      ↓`
`{admissible φ} / ~  →  {admissible wild ρ} / ~`.

The representation `χ_ρ` need not be irreducible in this generality. For classical groups it is
one-dimensional, by `TauCeti.Langlands.ExtendedWildParameter.finrank_rep_eq_one`.

## Main definitions

* `TauCeti.Langlands.EnhancedParameter`, `TauCeti.Langlands.ExtendedWildParameter`: the two kinds of
  pairs, with their conjugacy relations `IsConjugate`.
* `TauCeti.Langlands.EnhancedParameter.toExtendedWildParameter`: restriction to wild inertia.
* `TauCeti.Langlands.EnhancedParameterClass`, `TauCeti.Langlands.ExtendedWildParameterClass`: the
  sets of conjugacy classes `Lang(G)` and `Wild(G)`.
* `TauCeti.Langlands.EnhancedParameterClass.restrictWild`: the map `Lang(G) → Wild(G)`.
* `TauCeti.Langlands.EnhancedParameterClass.paramClass`,
  `TauCeti.Langlands.ExtendedWildParameterClass.paramClass`: the forgetful maps.

## Main results

* `TauCeti.Langlands.EnhancedParameter.IsConjugate.toExtendedWildParameter`: restriction to wild
  inertia does not depend on the representative of a conjugacy class.
* `TauCeti.Langlands.EnhancedParameterClass.restrictWild_surjective`: `Lang(G) → Wild(G)` is
  surjective.
* `TauCeti.Langlands.ExtendedWildParameterClass.paramClass_restrictWild`: the square above
  commutes.
* `TauCeti.Langlands.ExtendedWildParameterClass.paramClass_surjective`: every admissible wild
  parameter underlies an extended one.
* `TauCeti.Langlands.ExtendedWildParameter.isTrivial_rep_of_param_eq_ofSection_inr`: if `P`
  acts trivially on `G(k)`, then for the parameter `p ↦ (1, p)` the representation of the wild
  enhancement group is trivial.

## References

* R. Kurinczuk, D. Skodlerack, S. Stevens, *Endo-parameters for p-adic classical groups*,
  Invent. Math. 223 (2021), §1.21.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat
open scoped MatrixGroups SemidirectProduct

namespace TauCeti.Langlands

universe u v w w' w'' e

variable {k : Type u} [Field k] [TopologicalSpace k] {H : _root_.CommHopfAlgCat.{u} k}
  {W : Type v} [Group W] [TopologicalSpace W]

/-! ### Enhanced parameters -/

/-- An **enhanced parameter** `(φ, χ)`: an admissible parameter `φ` with an irreducible
representation `χ` of its enhancement group `S_φ` over a field `E`, the complex numbers in the main
example. -/
structure EnhancedParameter (σ : W →* Aut H) [Finite σ.range] (I : Subgroup W)
    [IsTopologicalGroup (LGroup σ k)] (E : Type e) [Field E] where
  /-- The underlying admissible parameter. -/
  param : AdmissibleParameter σ I
  /-- The enhancement, a representation of the enhancement group. -/
  rep : Rep.{w} E (param.toMonoidHom.EnhancementGroup rightHom)
  /-- The enhancement is irreducible. -/
  isIrreducible : rep.ρ.IsIrreducible

variable {σ : W →* Aut H} [Finite σ.range] {I : Subgroup W} [IsTopologicalGroup (LGroup σ k)]
  {E : Type e} [Field E]

namespace EnhancedParameter

/-- Two enhanced parameters `(φ, χ)` and `(φ', χ')` are **conjugate** if some `x` in the kernel of
the projection to `W` conjugates `φ` to `φ'` and some linear isomorphism intertwines `χ` with the
pullback of `χ'` along conjugation by `x`. -/
def IsConjugate (φ : EnhancedParameter.{u, v, w} σ I E) (φ' : EnhancedParameter.{u, v, w'} σ I E) :
    Prop :=
  ∃ (x : (rightHom : LGroup σ k →* W).ker) (h : x • φ.param = φ'.param)
    (e : φ.rep.V ≃ₗ[E] φ'.rep.V), φ.rep.ρ.IsIntertwiningMap
      (φ'.rep.ρ.comp (MonoidHom.enhancementGroupConj rightHom (x : LGroup σ k)
        (AdmissibleParameter.conj_comp_toMonoidHom h) : _ →* _)) (e : φ.rep.V →ₗ[E] φ'.rep.V)

theorem isConjugate_iff {φ : EnhancedParameter.{u, v, w} σ I E}
    {φ' : EnhancedParameter.{u, v, w'} σ I E} : φ.IsConjugate φ' ↔
    ∃ (x : (rightHom : LGroup σ k →* W).ker) (h : x • φ.param = φ'.param)
      (e : φ.rep.V ≃ₗ[E] φ'.rep.V), φ.rep.ρ.IsIntertwiningMap
        (φ'.rep.ρ.comp (MonoidHom.enhancementGroupConj rightHom (x : LGroup σ k)
          (AdmissibleParameter.conj_comp_toMonoidHom h) : _ →* _)) (e : φ.rep.V →ₗ[E] φ'.rep.V) :=
  Iff.rfl

/-- Every enhanced parameter is conjugate to itself. -/
@[refl]
theorem IsConjugate.refl (φ : EnhancedParameter.{u, v, w} σ I E) : φ.IsConjugate φ :=
  ⟨1, one_smul _ _, LinearEquiv.refl _ _, by
    simpa using φ.rep.ρ.isIntertwiningMap_id⟩

/-- Conjugacy of enhanced parameters is symmetric. -/
@[symm]
theorem IsConjugate.symm {φ : EnhancedParameter.{u, v, w} σ I E}
    {φ' : EnhancedParameter.{u, v, w'} σ I E} (h : φ.IsConjugate φ') : φ'.IsConjugate φ := by
  obtain ⟨x, h, e, he⟩ := h
  refine ⟨x⁻¹, by rw [← h, inv_smul_smul], e.symm, ?_⟩
  simpa only [MonoidHom.enhancementGroupConj_symm, Subgroup.coe_inv] using he.symm

/-- Conjugacy of enhanced parameters is transitive. -/
@[trans]
theorem IsConjugate.trans {φ : EnhancedParameter.{u, v, w} σ I E}
    {φ' : EnhancedParameter.{u, v, w'} σ I E} {φ'' : EnhancedParameter.{u, v, w''} σ I E}
    (h : φ.IsConjugate φ') (h' : φ'.IsConjugate φ'') : φ.IsConjugate φ'' := by
  obtain ⟨x, h, e, he⟩ := h
  obtain ⟨y, h', e', he'⟩ := h'
  refine ⟨y * x, by rw [mul_smul, h, h'], e.trans e', ?_⟩
  simpa only [← MulEquiv.toMonoidHom_trans, MonoidHom.enhancementGroupConj_trans,
    Subgroup.coe_mul, LinearEquiv.coe_trans] using he.trans he'

variable (σ I E) in
/-- Conjugacy of enhanced parameters is an equivalence relation. -/
instance setoid : Setoid (EnhancedParameter.{u, v, w} σ I E) where
  r := IsConjugate
  iseqv := ⟨.refl, .symm, .trans⟩

theorem equiv_iff {φ φ' : EnhancedParameter.{u, v, w} σ I E} : φ ≈ φ' ↔ φ.IsConjugate φ' :=
  Iff.rfl

end EnhancedParameter

/-! ### Extended wild parameters -/

variable {P : Subgroup W} [P.Normal]

variable (σ I E P) in
/-- An **extended wild parameter** `(ρ, χ_ρ)`: a wild inertial parameter `ρ` with a representation
`χ_ρ` of its wild enhancement group `S_ρ` that is isomorphic to the restriction to `S_ρ` of an
irreducible enhancement of some admissible extension of `ρ`. The extension and its enhancement are
not part of the data. -/
structure ExtendedWildParameter (hW : Subgroup.center W = ⊥) where
  /-- The underlying wild inertial parameter. -/
  param : WildInertialParameter (rightHom : LGroup σ k →* W) P.subtype
  /-- The representation of the wild enhancement group. -/
  rep : Rep.{w} E param.WildEnhancementGroup
  /-- The representation is the restriction of an enhancement of an admissible extension. -/
  exists_enhancedParameter : ∃ (φ : EnhancedParameter.{u, v, w} σ I E)
    (h : φ.param.toWildInertialParameter P.subtype = param), Nonempty (rep ≅
      (param.restrictEnhancement hW (AdmissibleParameter.range_le_twistedCentralizer h) E).obj
        φ.rep)

variable {hW : Subgroup.center W = ⊥}

namespace ExtendedWildParameter

/-- The wild inertial parameter underlying an extended wild parameter is admissible. -/
@[simp]
theorem param_mem (ω : ExtendedWildParameter.{u, v, w} σ I E P hW) :
    ω.param ∈ admissibleWildParameters σ I P.subtype :=
  let ⟨φ, h, _⟩ := ω.exists_enhancedParameter
  mem_admissibleWildParameters.mpr ⟨φ.param, h⟩

/-- Two extended wild parameters `(ρ, χ)` and `(ρ', χ')` are **conjugate** if some `x` in the kernel
of the projection to `W` conjugates `ρ` to `ρ'` and some linear isomorphism intertwines `χ` with the
pullback of `χ'` along conjugation by `x`. The isomorphism of wild enhancement groups given by
conjugation does not depend on `x`
(`TauCeti.WildInertialParameter.wildEnhancementGroupConj_eq`). -/
def IsConjugate (ω : ExtendedWildParameter.{u, v, w} σ I E P hW)
    (ω' : ExtendedWildParameter.{u, v, w'} σ I E P hW) : Prop :=
  ∃ (x : (rightHom : LGroup σ k →* W).ker) (h : x • ω.param = ω'.param)
    (e : ω.rep.V ≃ₗ[E] ω'.rep.V), ω.rep.ρ.IsIntertwiningMap
      (ω'.rep.ρ.comp (WildInertialParameter.wildEnhancementGroupConj x h : _ →* _))
      (e : ω.rep.V →ₗ[E] ω'.rep.V)

theorem isConjugate_iff {ω : ExtendedWildParameter.{u, v, w} σ I E P hW}
    {ω' : ExtendedWildParameter.{u, v, w'} σ I E P hW} : ω.IsConjugate ω' ↔
    ∃ (x : (rightHom : LGroup σ k →* W).ker) (h : x • ω.param = ω'.param)
      (e : ω.rep.V ≃ₗ[E] ω'.rep.V), ω.rep.ρ.IsIntertwiningMap
        (ω'.rep.ρ.comp (WildInertialParameter.wildEnhancementGroupConj x h : _ →* _))
        (e : ω.rep.V →ₗ[E] ω'.rep.V) :=
  Iff.rfl

/-- Every extended wild parameter is conjugate to itself. -/
@[refl]
theorem IsConjugate.refl (ω : ExtendedWildParameter.{u, v, w} σ I E P hW) : ω.IsConjugate ω :=
  ⟨1, one_smul _ _, LinearEquiv.refl _ _, by
    simpa using ω.rep.ρ.isIntertwiningMap_id⟩

/-- Conjugacy of extended wild parameters is symmetric. -/
@[symm]
theorem IsConjugate.symm {ω : ExtendedWildParameter.{u, v, w} σ I E P hW}
    {ω' : ExtendedWildParameter.{u, v, w'} σ I E P hW} (h : ω.IsConjugate ω') :
    ω'.IsConjugate ω := by
  obtain ⟨x, h, e, he⟩ := h
  refine ⟨x⁻¹, by rw [← h, inv_smul_smul], e.symm, ?_⟩
  simpa only [WildInertialParameter.wildEnhancementGroupConj_symm] using he.symm

/-- Conjugacy of extended wild parameters is transitive. -/
@[trans]
theorem IsConjugate.trans {ω : ExtendedWildParameter.{u, v, w} σ I E P hW}
    {ω' : ExtendedWildParameter.{u, v, w'} σ I E P hW}
    {ω'' : ExtendedWildParameter.{u, v, w''} σ I E P hW}
    (h : ω.IsConjugate ω') (h' : ω'.IsConjugate ω'') : ω.IsConjugate ω'' := by
  obtain ⟨x, h, e, he⟩ := h
  obtain ⟨y, h', e', he'⟩ := h'
  refine ⟨y * x, by rw [mul_smul, h, h'], e.trans e', ?_⟩
  simpa only [← MulEquiv.toMonoidHom_trans, WildInertialParameter.wildEnhancementGroupConj_trans,
    LinearEquiv.coe_trans] using he.trans he'

variable (σ I E P hW) in
/-- Conjugacy of extended wild parameters is an equivalence relation. -/
instance setoid : Setoid (ExtendedWildParameter.{u, v, w} σ I E P hW) where
  r := IsConjugate
  iseqv := ⟨.refl, .symm, .trans⟩

theorem equiv_iff {ω ω' : ExtendedWildParameter.{u, v, w} σ I E P hW} :
    ω ≈ ω' ↔ ω.IsConjugate ω' :=
  Iff.rfl

end ExtendedWildParameter

/-! ### Restriction to wild inertia -/

namespace EnhancedParameter

variable (P hW) in
/-- The **restriction of an enhanced parameter to wild inertia**: the pair `(φ|_P, χ|_{S_ρ})` for
an enhanced parameter `(φ, χ)`, where `ρ = φ|_P`. -/
def toExtendedWildParameter (φ : EnhancedParameter.{u, v, w} σ I E) :
    ExtendedWildParameter.{u, v, w} σ I E P hW where
  param := φ.param.toWildInertialParameter P.subtype
  rep := ((φ.param.toWildInertialParameter P.subtype).restrictEnhancement hW
    (AdmissibleParameter.range_le_twistedCentralizer rfl) E).obj φ.rep
  exists_enhancedParameter := ⟨φ, rfl, ⟨Iso.refl _⟩⟩

@[simp]
theorem param_toExtendedWildParameter (φ : EnhancedParameter.{u, v, w} σ I E) :
    (φ.toExtendedWildParameter P hW).param = φ.param.toWildInertialParameter P.subtype :=
  (rfl)

/-- The representation in the restriction to wild inertia is the restriction of the enhancement. -/
theorem toExtendedWildParameter_def (φ : EnhancedParameter.{u, v, w} σ I E) :
    φ.toExtendedWildParameter P hW =
      ⟨φ.param.toWildInertialParameter P.subtype,
        ((φ.param.toWildInertialParameter P.subtype).restrictEnhancement hW
          (AdmissibleParameter.range_le_twistedCentralizer rfl) E).obj φ.rep,
        φ, rfl, ⟨Iso.refl _⟩⟩ :=
  (rfl)

/-- Restriction to wild inertia takes conjugate enhanced parameters to conjugate extended wild
parameters. -/
theorem IsConjugate.toExtendedWildParameter {φ : EnhancedParameter.{u, v, w} σ I E}
    {φ' : EnhancedParameter.{u, v, w'} σ I E} (h : φ.IsConjugate φ') :
    (φ.toExtendedWildParameter P hW).IsConjugate (φ'.toExtendedWildParameter P hW) := by
  obtain ⟨x, h, e, he⟩ := h
  refine ⟨x, by simp [← h], e, ⟨fun s v ↦ ?_⟩⟩
  have hs := WildInertialParameter.toEnhancementGroup_wildEnhancementGroupConj hW x
    (ρ' := φ'.param.toWildInertialParameter P.subtype) (by simp [← h])
    (AdmissibleParameter.conj_comp_toMonoidHom h)
    (AdmissibleParameter.range_le_twistedCentralizer rfl) s
  -- By definition, the restricted representations act through `toEnhancementGroup`.
  exact (he.isIntertwining _ v).trans (congr(φ'.rep.ρ $hs (e v))).symm

end EnhancedParameter

/-- Every extended wild parameter is conjugate to the restriction of an enhanced parameter. -/
theorem ExtendedWildParameter.exists_isConjugate_toExtendedWildParameter
    (ω : ExtendedWildParameter.{u, v, w} σ I E P hW) :
    ∃ φ : EnhancedParameter.{u, v, w} σ I E, (φ.toExtendedWildParameter P hW).IsConjugate ω := by
  obtain ⟨_, V, φ, rfl, ⟨i⟩⟩ := ω
  refine ⟨φ, ?_⟩
  rw [EnhancedParameter.toExtendedWildParameter_def]
  refine ⟨1, one_smul _ _, (Representation.equivOfIso i.symm).toLinearEquiv, ?_⟩
  rw [WildInertialParameter.wildEnhancementGroupConj_self]
  exact ⟨(Representation.equivOfIso i.symm).isIntertwining⟩

/-! ### Conjugacy classes -/

variable (σ I E) in
/-- The conjugacy classes of enhanced parameters. For the L-group of a reductive group `G` over a
nonarchimedean local field and `E = ℂ` this is the set `Lang(G)`. -/
abbrev EnhancedParameterClass : Type _ :=
  Quotient (EnhancedParameter.setoid.{u, v, w} σ I E)

variable (σ I E P hW) in
/-- The conjugacy classes of extended wild parameters. For the L-group of a reductive group `G` over
a nonarchimedean local field and `E = ℂ` this is the set `Wild(G)`. -/
abbrev ExtendedWildParameterClass : Type _ :=
  Quotient (ExtendedWildParameter.setoid.{u, v, w} σ I E P hW)

namespace EnhancedParameterClass

/-- The conjugacy class of the admissible parameter underlying an enhanced parameter. -/
def paramClass : EnhancedParameterClass.{u, v, w} σ I E →
    MulAction.orbitRel.Quotient (rightHom : LGroup σ k →* W).ker (AdmissibleParameter σ I) :=
  Quotient.map EnhancedParameter.param fun _ _ ⟨x, h, _⟩ ↦
    (MulAction.orbitRel _ _).symm (MulAction.orbitRel_apply.mpr ⟨x, h⟩)

@[simp]
theorem paramClass_mk (φ : EnhancedParameter.{u, v, w} σ I E) :
    paramClass (Quotient.mk _ φ) = Quotient.mk _ φ.param :=
  (rfl)

variable (P hW) in
/-- **Restriction of enhanced parameters to wild inertia on conjugacy classes**, the map
`Lang(G) → Wild(G)` that sends the class of `(φ, χ)` to the class of `(φ|_P, χ|_{S_ρ})`. -/
def restrictWild : EnhancedParameterClass.{u, v, w} σ I E →
    ExtendedWildParameterClass.{u, v, w} σ I E P hW :=
  Quotient.map (·.toExtendedWildParameter P hW) fun _ _ h ↦ h.toExtendedWildParameter

@[simp]
theorem restrictWild_mk (φ : EnhancedParameter.{u, v, w} σ I E) :
    restrictWild P hW (Quotient.mk _ φ) = Quotient.mk _ (φ.toExtendedWildParameter P hW) :=
  (rfl)

/-- Every conjugacy class of extended wild parameters is the restriction of a conjugacy class of
enhanced parameters. -/
theorem restrictWild_surjective :
    Function.Surjective (restrictWild.{u, v, w} (σ := σ) (I := I) (E := E) P hW) := by
  rintro ⟨ω⟩
  obtain ⟨φ, h⟩ := ω.exists_isConjugate_toExtendedWildParameter
  exact ⟨Quotient.mk _ φ, (restrictWild_mk φ).trans (Quotient.sound h)⟩

end EnhancedParameterClass

namespace ExtendedWildParameterClass

/-- The **forgetful map** from conjugacy classes of extended wild parameters to conjugacy classes of
admissible wild parameters. -/
def paramClass : ExtendedWildParameterClass.{u, v, w} σ I E P hW →
    MulAction.orbitRel.Quotient (rightHom : LGroup σ k →* W).ker
      (admissibleWildParameters σ I P.subtype) :=
  Quotient.map' (fun ω ↦ ⟨ω.param, ω.param_mem⟩) fun _ _ ⟨x, h, _⟩ ↦
    (MulAction.orbitRel _ _).symm (MulAction.orbitRel_apply.mpr ⟨x, Subtype.ext h⟩)

@[simp]
theorem paramClass_mk (ω : ExtendedWildParameter.{u, v, w} σ I E P hW) :
    paramClass (Quotient.mk _ ω) = Quotient.mk _ ⟨ω.param, ω.param_mem⟩ :=
  (rfl)

/-- **Forgetting the enhancement commutes with restriction to wild inertia.** The composite of
`Lang(G) → Wild(G)` with the forgetful map is the restriction of the underlying parameter. -/
@[simp]
theorem paramClass_restrictWild (c : EnhancedParameterClass.{u, v, w} σ I E) :
    paramClass (c.restrictWild P hW) = AdmissibleParameter.wildClass P.subtype c.paramClass := by
  induction c using Quotient.inductionOn with
  | h φ => simp

end ExtendedWildParameterClass

/-! ### Trivial enhancements -/

section Trivial

variable (E) in
/-- The enhancement of an admissible parameter by the trivial character of its enhancement group. -/
def AdmissibleParameter.trivialEnhancement (φ : AdmissibleParameter σ I) :
    EnhancedParameter.{u, v, e} σ I E where
  param := φ
  rep := Rep.trivial E _ E
  isIrreducible := Representation.isIrreducible_trivial_self

@[simp]
theorem AdmissibleParameter.param_trivialEnhancement (φ : AdmissibleParameter σ I) :
    (φ.trivialEnhancement E).param = φ :=
  (rfl)

/-- The representation in the trivial enhancement is the trivial one-dimensional representation. -/
@[simp]
theorem AdmissibleParameter.rep_trivialEnhancement (φ : AdmissibleParameter σ I) :
    (φ.trivialEnhancement E).rep = Rep.trivial E _ E :=
  (rfl)

/-- Every conjugacy class of admissible parameters comes from an enhanced parameter. -/
theorem EnhancedParameterClass.paramClass_surjective :
    Function.Surjective (paramClass.{u, v, e} (σ := σ) (I := I) (E := E)) :=
  Quotient.map_surjective _ fun φ ↦ ⟨φ.trivialEnhancement E, φ.param_trivialEnhancement⟩

/-- Every conjugacy class of admissible wild parameters comes from an extended wild parameter. -/
theorem ExtendedWildParameterClass.paramClass_surjective :
    Function.Surjective (paramClass.{u, v, e} (σ := σ) (I := I) (E := E) (P := P) (hW := hW)) := by
  intro c
  obtain ⟨c', rfl⟩ := ((AdmissibleParameter.wildClass_surjective _).comp
    (EnhancedParameterClass.paramClass_surjective (E := E))) c
  exact ⟨c'.restrictWild P hW, paramClass_restrictWild c'⟩

end Trivial

/-! ### Trivial dual-group component -/

/-- Let `P` act trivially on `G(k)`. For an extended wild parameter whose underlying parameter is
`p ↦ (1, p)`, the wild enhancement group is trivial, so its representation is trivial. -/
theorem ExtendedWildParameter.isTrivial_rep_of_param_eq_ofSection_inr
    (ω : ExtendedWildParameter.{u, v, w} σ I E P hW) (hP : P ≤ (pointsAction σ k).ker)
    (h : ω.param = .ofSection inr rightHom_comp_inr) : ω.rep.ρ.IsTrivial := by
  have : Subsingleton ω.param.WildEnhancementGroup := h ▸
    WildInertialParameter.subsingleton_wildEnhancementGroup_ofSection_inr hP hW
  exact ⟨fun s ↦ by rw [Subsingleton.elim s 1, map_one, Module.End.one_eq_id]⟩

end TauCeti.Langlands
