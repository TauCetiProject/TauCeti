/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import TauCeti.RepresentationTheory.BaseChange
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.LocalProperties.FinitePresentation
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.LinearAlgebra.LinearMap.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Rearrange
import TauCeti.RepresentationTheory.BaseChange.HomSubmodule
import TauCeti.RepresentationTheory.BaseChange.Intertwiner
import TauCeti.RepresentationTheory.Intertwining.Span
import TauCeti.RingTheory.Flat.FaithfullyFlat.LiftBaseChange
import TauCeti.RingTheory.Localization.Finiteness
import TauCeti.RingTheory.RingHom.FaithfullyFlat
import TauCeti.RingTheory.Support.Fiber

/-!
# Representations that are isomorphic locally on the base

Let `R` be a commutative ring. Two `R`-linear representations `ρ` and `σ` of a monoid are *locally
isomorphic* if every point of `Spec R` has a basic open neighbourhood `D(f)` over which they become
isomorphic. This is the notion used to prescribe the local type of a module with extra
endomorphisms, such as a module over `O ⊗ R` for an order `O`: one asks that it be locally
isomorphic to a given standard module.

## Main definitions

* `Representation.IsLocallyIsomorphic ρ σ`: locally on `Spec R`, `ρ` and `σ` are isomorphic.

## Main results

* `Representation.IsLocallyIsomorphic.refl`, `.symm`, `.trans`: this is an equivalence relation.
* `Representation.IsLocallyIsomorphic.baseChange`: it is stable under every change of the base
  ring.
* `Representation.IsLocallyIsomorphic.finite`,
  `Representation.IsLocallyIsomorphic.finitePresentation`,
  `Representation.IsLocallyIsomorphic.projective`: a representation locally isomorphic to one on a
  finite, finitely presented, or finite projective module lives on such a module.
* `Representation.IsLocallyIsomorphic.of_nonempty_equiv_baseChange`,
  `Representation.IsLocallyIsomorphic.of_baseChange`: representations that become isomorphic, or
  locally isomorphic, over a faithfully flat `R`-algebra `S` are locally isomorphic over `R`, if
  `σ` lives on a finitely presented module and the operators `(ρ g, σ g)` are linear combinations
  of finitely many of them.

## Implementation notes

The descent from a faithfully flat algebra `S` to a Zariski neighbourhood of a prime `p` goes
through the residue field `κ` of `p`. Let `H ⊆ Hom_κ(κ ⊗ W, κ ⊗ V)` be the span of the images of
the intertwiners from `σ` to `ρ`, and `E ⊆ End_κ(κ ⊗ W)` that of the endomorphisms of `σ`.
Intertwiners commute with flat extension of scalars, so an isomorphism over `S` identifies the spans
of `E` and `H` over `κ ⊗ S`. Then `H` contains an isomorphism, by the form
`Submodule.exists_bijective_of_equiv_baseChange` of the Noether–Deuring theorem. Up to a scalar it
comes from an intertwiner over `R`, which is surjective in a neighbourhood of `p` by Nakayama's
lemma, and then also injective.

## References

* C. W. Curtis and I. Reiner, *Representation theory of finite groups and associative algebras*,
  Theorem 29.7 (Noether–Deuring).
* M. Rapoport and T. Zink, *Period spaces for `p`-divisible groups*, Proposition A.4.
-/

public section

open Module TensorProduct

universe u

namespace Representation

variable {R G V W U : Type*} [CommRing R] [Monoid G] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]

/-- Two representations of a monoid over a commutative ring `R` are locally isomorphic if every
prime of `R` has a basic open neighbourhood `D(f)` such that they become isomorphic over
`R[1/f]`. -/
def IsLocallyIsomorphic (ρ : Representation R G V) (σ : Representation R G W) : Prop :=
  ∀ p : PrimeSpectrum R, ∃ f ∉ p.asIdeal,
    Nonempty ((ρ.baseChange (Localization.Away f)).Equiv (σ.baseChange (Localization.Away f)))

variable {ρ : Representation R G V} {σ : Representation R G W} {τ : Representation R G U}

/-- Two representations are locally isomorphic exactly when every prime of `R` has a basic open
neighbourhood `D(f)` such that they become isomorphic over `R[1/f]`. -/
theorem isLocallyIsomorphic_iff : ρ.IsLocallyIsomorphic σ ↔ ∀ p : PrimeSpectrum R,
    ∃ f ∉ p.asIdeal, Nonempty
      ((ρ.baseChange (Localization.Away f)).Equiv (σ.baseChange (Localization.Away f))) :=
  Iff.rfl

/-- If two representations are isomorphic over `R[1/f]`, they are isomorphic over every
`R`-algebra in which `f` is invertible. -/
theorem nonempty_equiv_baseChange_of_isUnit {f : R}
    (h : Nonempty
      ((ρ.baseChange (Localization.Away f)).Equiv (σ.baseChange (Localization.Away f))))
    (A : Type*) [CommRing A] [Algebra R A] (hf : IsUnit (algebraMap R A f)) :
    Nonempty ((ρ.baseChange A).Equiv (σ.baseChange A)) := by
  obtain ⟨e⟩ := h
  algebraize [IsLocalization.Away.lift (S := Localization.Away f) f hf]
  have : IsScalarTower R (Localization.Away f) A :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq f hf x).symm
  exact ⟨(baseChangeTowerEquiv ρ).symm.trans
    ((e.baseChange A).trans (baseChangeTowerEquiv σ))⟩

namespace IsLocallyIsomorphic

/-- Isomorphic representations are locally isomorphic. -/
theorem of_equiv (e : ρ.Equiv σ) : ρ.IsLocallyIsomorphic σ := fun p ↦
  ⟨1, p.asIdeal.one_notMem, ⟨e.baseChange _⟩⟩

/-- Every representation is locally isomorphic to itself. -/
@[refl]
protected theorem refl (ρ : Representation R G V) : ρ.IsLocallyIsomorphic ρ :=
  of_equiv (.refl ρ)

/-- Being locally isomorphic is symmetric. -/
@[symm]
protected theorem symm (h : ρ.IsLocallyIsomorphic σ) : σ.IsLocallyIsomorphic ρ := fun p ↦
  let ⟨f, hf, ⟨e⟩⟩ := h p
  ⟨f, hf, ⟨e.symm⟩⟩

/-- Being locally isomorphic is transitive. -/
@[trans]
protected theorem trans (h : ρ.IsLocallyIsomorphic σ) (h' : σ.IsLocallyIsomorphic τ) :
    ρ.IsLocallyIsomorphic τ := fun p ↦ by
  obtain ⟨f, hf, e⟩ := h p
  obtain ⟨g, hg, e'⟩ := h' p
  have hu : IsUnit (algebraMap R (Localization.Away (f * g)) f * algebraMap R _ g) := by
    simpa only [map_mul] using
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f * g)) (f * g)
  obtain ⟨e⟩ := nonempty_equiv_baseChange_of_isUnit e _ (isUnit_of_mul_isUnit_left hu)
  obtain ⟨e'⟩ := nonempty_equiv_baseChange_of_isUnit e' _ (isUnit_of_mul_isUnit_right hu)
  exact ⟨f * g, p.isPrime.mul_notMem hf hg, ⟨e.trans e'⟩⟩

/-- Extension of scalars along any map of base rings preserves locally isomorphic
representations. -/
theorem baseChange (h : ρ.IsLocallyIsomorphic σ) (S : Type*) [CommRing S] [Algebra R S] :
    (ρ.baseChange S).IsLocallyIsomorphic (σ.baseChange S) := fun p ↦ by
  obtain ⟨f, hf, e⟩ := h (p.comap (algebraMap R S))
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (algebraMap R S f))
    (algebraMap R S f)
  rw [← IsScalarTower.algebraMap_apply] at hu
  obtain ⟨e⟩ := nonempty_equiv_baseChange_of_isUnit e _ hu
  refine ⟨algebraMap R S f, hf, ?_⟩
  exact ⟨(baseChangeTowerEquiv ρ).trans (e.trans (baseChangeTowerEquiv σ).symm)⟩

/-- If `ρ` and `σ` are locally isomorphic, the elements `f` of `R` such that they become isomorphic
over `R[1/f]` generate the unit ideal. -/
theorem span_eq_top (h : ρ.IsLocallyIsomorphic σ) :
    Ideal.span {f : R | Nonempty
      ((ρ.baseChange (Localization.Away f)).Equiv (σ.baseChange (Localization.Away f)))} = ⊤ := by
  by_contra hne
  obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨f, hf, e⟩ := h ⟨I, hI.isPrime⟩
  exact hf (hle (Ideal.subset_span e))

/-- A representation locally isomorphic to one on a finite module lives on a finite module. -/
theorem finite [Module.Finite R W] (h : ρ.IsLocallyIsomorphic σ) : Module.Finite R V :=
  .of_localizationSpan' (Rₚ := fun f ↦ Localization.Away f.val) _ h.span_eq_top
    (fun f ↦ TensorProduct.mk R (Localization.Away f.val) V 1)
    fun ⟨_, ⟨e⟩⟩ ↦ .equiv e.toLinearEquiv.symm

/-- A representation locally isomorphic to one on a finitely presented module lives on a finitely
presented module. -/
theorem finitePresentation [Module.FinitePresentation R W] (h : ρ.IsLocallyIsomorphic σ) :
    Module.FinitePresentation R V :=
  .of_localizationSpan' (Rₚ := fun f ↦ Localization.Away f.val) _ h.span_eq_top
    (fun f ↦ TensorProduct.mk R (Localization.Away f.val) V 1)
    fun ⟨_, ⟨e⟩⟩ ↦ .of_equiv e.toLinearEquiv.symm

/-- A representation locally isomorphic to one on a finite projective module lives on a projective
module. -/
theorem projective [Module.Finite R W] [Module.Projective R W] (h : ρ.IsLocallyIsomorphic σ) :
    Module.Projective R V := by
  have := Module.finitePresentation_of_projective R W
  have := h.finitePresentation
  refine Module.projective_of_localization_maximal' (fun P _ ↦ Localization.AtPrime P)
    (fun P _ ↦ Localization.AtPrime P ⊗[R] V)
    (fun P _ ↦ TensorProduct.mk R (Localization.AtPrime P) V 1) fun P hP ↦ ?_
  obtain ⟨f, hf, e⟩ := h ⟨P, hP.isPrime⟩
  obtain ⟨e⟩ := nonempty_equiv_baseChange_of_isUnit e (Localization.AtPrime P)
    (IsLocalization.map_units _ (⟨f, hf⟩ : P.primeCompl))
  exact .of_equiv e.toLinearEquiv.symm

end IsLocallyIsomorphic

/-! ### Faithfully flat descent -/

/-- The span over `A` of the extensions of scalars of the maps in `U`. -/
private abbrev baseChangeSpan {R X Y : Type*} (A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (U : Submodule R (X →ₗ[R] Y)) :
    Submodule A (A ⊗[R] X →ₗ[A] A ⊗[R] Y) :=
  Submodule.span A (LinearMap.baseChangeHom R A X Y '' (U : Set (X →ₗ[R] Y)))

section Descent

section Tower

-- Two `R`-algebras `κ` and `S`, later a residue field and a faithfully flat algebra, and an algebra
-- `L` over both.
variable (κ S L : Type*) [CommRing κ] [Algebra R κ] [CommRing S] [Algebra R S] [CommRing L]
  [Algebra κ L] [Algebra S L] [Algebra R L] [IsScalarTower R κ L] [IsScalarTower R S L]
  {X Y Z : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z]
  [Module R Z]

/-- An isomorphism `S ⊗ Y ≃ S ⊗ Z`, extended to `L` and read as an isomorphism between extensions of
scalars through `κ`. -/
private noncomputable def conj (φ : S ⊗[R] Y ≃ₗ[S] S ⊗[R] Z) :
    L ⊗[κ] (κ ⊗[R] Y) ≃ₗ[L] L ⊗[κ] (κ ⊗[R] Z) :=
  AlgebraTensorModule.baseChangeBaseChangeComm R κ S L Y ≪≫ₗ φ.baseChange S L _ _ ≪≫ₗ
    AlgebraTensorModule.baseChangeBaseChangeComm R S κ L Z

private theorem conj_symm (φ : S ⊗[R] Y ≃ₗ[S] S ⊗[R] Z) :
    (conj κ S L φ).symm = conj κ S L φ.symm := by
  refine LinearEquiv.ext fun x ↦ ?_
  simp only [conj, LinearEquiv.trans_symm, AlgebraTensorModule.baseChangeBaseChangeComm_symm,
    LinearEquiv.baseChange_symm, LinearEquiv.trans_apply]

/-- If composition with `φ` maps `U` into the span of `U'` over `S`, then composition with `conj φ`
maps the span of `U` over `κ` into the span of `U'` over `L`. -/
private theorem conj_comp_mem_span {U : Submodule R (X →ₗ[R] Y)} {U' : Submodule R (X →ₗ[R] Z)}
    (φ : S ⊗[R] Y ≃ₗ[S] S ⊗[R] Z)
    (h : ∀ u ∈ U, φ.toLinearMap ∘ₗ u.baseChange S ∈ baseChangeSpan S U') :
    ∀ u ∈ baseChangeSpan κ U,
      (conj κ S L φ).toLinearMap ∘ₗ u.baseChange L ∈ baseChangeSpan L (baseChangeSpan κ U') := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨u, hu, rfl⟩ := hu
    have key : (conj κ S L φ).toLinearMap ∘ₗ (u.baseChange κ).baseChange L =
        (AlgebraTensorModule.baseChangeBaseChangeComm R S κ L Z).toLinearMap ∘ₗ
          (φ.toLinearMap ∘ₗ u.baseChange S).baseChange L ∘ₗ
            (AlgebraTensorModule.baseChangeBaseChangeComm R κ S L X).toLinearMap := by
      ext x
      simp [conj]
    rw [LinearMap.baseChangeHom_apply, key]
    generalize φ.toLinearMap ∘ₗ u.baseChange S = x, h u hu = hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      refine Submodule.subset_span ⟨_, Submodule.subset_span ⟨u, hu, rfl⟩, ?_⟩
      ext w
      simp
    | zero => simp
    | add x y _ _ hx hy =>
      rw [LinearMap.baseChange_add, LinearMap.add_comp, LinearMap.comp_add]
      exact add_mem hx hy
    | smul c x _ hx =>
      rw [LinearMap.baseChange_smul, ← algebraMap_smul L c, LinearMap.smul_comp,
        LinearMap.comp_smul]
      exact Submodule.smul_mem _ _ hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [LinearMap.baseChange_add, LinearMap.comp_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [LinearMap.baseChange_smul, LinearMap.comp_smul, ← algebraMap_smul L c]
    exact Submodule.smul_mem _ _ hx

end Tower

/-- Representations which become isomorphic over a faithfully flat algebra have an intertwiner
which is an isomorphism over the residue field of a given prime. -/
private theorem exists_bijective_baseChange_residueField (S : Type*) [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [Module.Finite R V] [Module.FinitePresentation R W] {T : Set G}
    (hT : T.Finite) (hG : ∀ g, (ρ g, σ g) ∈ Submodule.span R ((fun t ↦ (ρ t, σ t)) '' T))
    (e : (ρ.baseChange S).Equiv (σ.baseChange S)) (p : Ideal R) [p.IsPrime] :
    ∃ u : IntertwiningMap σ ρ, Function.Bijective (u.toLinearMap.baseChange p.ResidueField) := by
  have hσρ (g) : (σ g, ρ g) ∈ Submodule.span R ((fun t ↦ (σ t, ρ t)) '' T) := by
    simpa [Submodule.map_span, Set.image_image] using
      Submodule.mem_map_of_mem (f := (LinearEquiv.prodComm R _ _).toLinearMap) (hG g)
  have hσσ (g) : (σ g, σ g) ∈ Submodule.span R ((fun t ↦ (σ t, σ t)) '' T) := by
    simpa [Submodule.map_span, Set.image_image] using
      Submodule.mem_map_of_mem (f := (LinearMap.snd R _ _).prod (.snd R _ _)) (hG g)
  have he : e.symm.toLinearEquiv.symm = e.toLinearEquiv :=
    LinearEquiv.ext fun x ↦ (LinearEquiv.symm_apply_eq _).2 (by simp)
  let κ := p.ResidueField
  let L := κ ⊗[R] S
  let : Algebra S L := Algebra.TensorProduct.rightAlgebra
  -- The spaces of intertwiners `σ → σ` and `σ → ρ`, and their spans over the residue field.
  let U := LinearMap.range (IntertwiningMap.toLinearMapl σ σ)
  let U' := LinearMap.range (IntertwiningMap.toLinearMapl σ ρ)
  have hφ := conj_comp_mem_span κ S L e.symm.toLinearEquiv (U := U) (U' := U') (by
    rintro _ ⟨u, rfl⟩
    have := toLinearMap_mem_span_image_baseChangeHom hT
      (isIntertwiningMap_of_forall_mem_span hσρ) (e.symm.toIntertwiningMap.comp (u.baseChange S))
    rwa [IntertwiningMap.comp_toLinearMap, IntertwiningMap.toLinearMap_baseChange] at this)
    LinearMap.id (Submodule.subset_span ⟨_, ⟨.id σ, rfl⟩, LinearMap.baseChange_id⟩)
  rw [LinearMap.baseChange_id, LinearMap.comp_id] at hφ
  obtain ⟨h, hh, hbij⟩ := (baseChangeSpan κ U').exists_bijective_of_equiv_baseChange
    (E := baseChangeSpan κ U) (fun _ hh _ he ↦ LinearMap.comp_mem_span_image_baseChangeHom
      (by rintro _ ⟨h, rfl⟩ _ ⟨e, rfl⟩; exact ⟨h.comp e, rfl⟩) hh he)
    (conj κ S L e.symm.toLinearEquiv) hφ (by
      rw [conj_symm, he]
      refine conj_comp_mem_span κ S L e.toLinearEquiv ?_
      rintro _ ⟨u, rfl⟩
      have := toLinearMap_mem_span_image_baseChangeHom hT
        (isIntertwiningMap_of_forall_mem_span hσσ) (e.toIntertwiningMap.comp (u.baseChange S))
      rwa [IntertwiningMap.comp_toLinearMap, IntertwiningMap.toLinearMap_baseChange] at this)
  -- Up to a scalar, `h` comes from an intertwiner over `R`.
  obtain ⟨s, hs, _, ⟨u, rfl⟩, hsu⟩ :=
    (LinearMap.mem_span_residueField_image_iff_exists_smul_eq _ p U').1 hh
  have hs : algebraMap R κ s ≠ 0 := by simpa [κ] using hs
  rw [IntertwiningMap.toLinearMapl_apply, LinearMap.baseChangeHom_apply,
    ← algebraMap_smul κ s h] at hsu
  refine ⟨u, ?_⟩
  rw [← hsu, LinearMap.coe_smul]
  exact (LinearEquiv.smulOfNeZero κ _ _ hs).bijective.comp hbij

namespace IsLocallyIsomorphic

/-- **Faithfully flat descent of local isomorphisms.** Let `ρ` and `σ` be representations of a
monoid over `R`, with `σ` on a finitely presented module, such that the pairs `(ρ g, σ g)` are
linear combinations of finitely many of them. If `ρ` and `σ` become isomorphic over a faithfully
flat `R`-algebra `S`, they are isomorphic locally on `Spec R`. -/
theorem of_nonempty_equiv_baseChange (S : Type*) [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [Module.FinitePresentation R W] {T : Set G} (hT : T.Finite)
    (hG : ∀ g, (ρ g, σ g) ∈ Submodule.span R ((fun t ↦ (ρ t, σ t)) '' T))
    (h : Nonempty ((ρ.baseChange S).Equiv (σ.baseChange S))) : ρ.IsLocallyIsomorphic σ := by
  obtain ⟨e⟩ := h
  have : Module.Finite S (S ⊗[R] V) := .equiv e.symm.toLinearEquiv
  have : Module.Finite R V := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S
  intro ⟨p, hp⟩
  obtain ⟨u, hu⟩ := exists_bijective_baseChange_residueField S hT hG e p
  obtain ⟨f, hfp, hf⟩ :=
    u.toLinearMap.exists_surjective_baseChange_away_of_residueField p hu.surjective
  let A := Localization.Away f
  let B := A ⊗[R] S
  let : Algebra S B := Algebra.TensorProduct.rightAlgebra
  refine ⟨f, hfp, ⟨((u.baseChange A).ofBijective ?_).symm⟩⟩
  rw [← IntertwiningMap.coe_toLinearMap, IntertwiningMap.toLinearMap_baseChange]
  exact LinearMap.bijective_of_surjective_of_surjective_baseChange B hf _
    (conj A S B e.symm.toLinearEquiv).symm.surjective

/-- Locally isomorphic representations become isomorphic over some faithfully flat `R`-algebra. -/
theorem exists_faithfullyFlat_nonempty_equiv_baseChange {R : Type u} [CommRing R] [Module R V]
    [Module R W] {ρ : Representation R G V} {σ : Representation R G W}
    (h : ρ.IsLocallyIsomorphic σ) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S), Module.FaithfullyFlat R S ∧
      Nonempty ((ρ.baseChange S).Equiv (σ.baseChange S)) := by
  -- The algebra is a finite product of localizations.
  obtain ⟨t, ht, hff⟩ := TauCeti.exists_finset_faithfullyFlat_pi_localizationAway
    (P := fun s : R ↦ Nonempty ((ρ.baseChange (Localization.Away s)).Equiv
      (σ.baseChange (Localization.Away s)))) fun m hm ↦ h ⟨m, hm.isPrime⟩
  let S := ∀ s : t, Localization.Away s.val
  refine ⟨S, inferInstance, inferInstance, hff, ?_⟩
  let _ (s : t) : Algebra S (Localization.Away s.val) := (Pi.evalRingHom _ s).toAlgebra
  have (s : t) : IsScalarTower R S (Localization.Away s.val) := .of_algebraMap_eq fun _ ↦ rfl
  have hS : RingHom.pi (fun s : t ↦ algebraMap S (Localization.Away s.val)) = .id S := by
    ext x s
    rw [RingHom.pi_apply, RingHom.algebraMap_toAlgebra, Pi.evalRingHom_apply, RingHom.id_apply]
  refine nonempty_equiv_of_forall_nonempty_equiv_baseChange (R := S)
    (A := fun s : t ↦ Localization.Away s.val) (hS ▸ Function.bijective_id) fun s ↦ ?_
  obtain ⟨e⟩ := ht s.val s.property
  exact ⟨(baseChangeTowerEquiv ρ).trans (e.trans (baseChangeTowerEquiv σ).symm)⟩

/-- **Being locally isomorphic descends along faithfully flat algebras.** Let `ρ` and `σ` be
representations of a monoid over `R`, with `σ` on a finitely presented module, such that the pairs
`(ρ g, σ g)` are linear combinations of finitely many of them. If `ρ` and `σ` become locally
isomorphic over a faithfully flat `R`-algebra `S`, they are locally isomorphic. -/
theorem of_baseChange (S : Type*) [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    [Module.FinitePresentation R W] {T : Set G} (hT : T.Finite)
    (hG : ∀ g, (ρ g, σ g) ∈ Submodule.span R ((fun t ↦ (ρ t, σ t)) '' T))
    (h : (ρ.baseChange S).IsLocallyIsomorphic (σ.baseChange S)) : ρ.IsLocallyIsomorphic σ := by
  obtain ⟨S', _, _, _, ⟨e⟩⟩ := h.exists_faithfullyFlat_nonempty_equiv_baseChange
  algebraize [(algebraMap S S').comp (algebraMap R S)]
  have : IsScalarTower R S S' := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.FaithfullyFlat R S' := .trans R S S'
  exact of_nonempty_equiv_baseChange S' hT hG
    ⟨(baseChangeTowerEquiv ρ).symm.trans (e.trans (baseChangeTowerEquiv σ))⟩

end IsLocallyIsomorphic

end Descent

end Representation
