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
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.RepresentationTheory.BaseChange.Intertwiner
import TauCeti.RepresentationTheory.BaseChange.NoetherDeuring
import TauCeti.RingTheory.RingHom.FaithfullyFlat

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
Intertwiners commute with flat extension of scalars, so an isomorphism over `S` identifies the right
`E`-modules `E` and `H` over `κ ⊗ S`. By the Noether–Deuring theorem they are isomorphic over `κ`,
and the generator of `H` is an isomorphism. Up to a scalar it comes from an intertwiner over `R`,
which is surjective in a neighbourhood of `p` by Nakayama's lemma, and then also injective.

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

section FieldLemma

variable {k L V W : Type*} [Field k] [CommRing L] [Algebra k L] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

variable (L) in
/-- The `L`-linear map `L ⊗ U → Hom_L(L ⊗ W, L ⊗ V)` for a space `U` of linear maps `W → V`. -/
private noncomputable def extendHom (U : Submodule k (W →ₗ[k] V)) :
    L ⊗[k] U →ₗ[L] L ⊗[k] W →ₗ[L] L ⊗[k] V :=
  (LinearMap.baseChangeHom k L W V ∘ₗ U.subtype).liftBaseChange L

private theorem extendHom_tmul (U : Submodule k (W →ₗ[k] V)) (a : L) (u : U) :
    extendHom L U (a ⊗ₜ u) = a • u.val.baseChange L := by simp [extendHom]

private theorem extendHom_injective [FiniteDimensional k W] (U : Submodule k (W →ₗ[k] V)) :
    Function.Injective (extendHom L U) := by
  have := Module.finitePresentation_of_projective k W
  have hb := Module.FinitePresentation.isBaseChange_map k W V L
  have h : extendHom L U = hb.equiv.toLinearMap ∘ₗ U.subtype.baseChange L := by
    ext u; simp [extendHom, IsBaseChange.equiv_tmul]
  rw [h]
  exact hb.equiv.injective.comp <|
    Module.Flat.lTensor_preserves_injective_linearMap (M := L) U.subtype U.injective_subtype

private theorem range_extendHom (U : Submodule k (W →ₗ[k] V)) :
    LinearMap.range (extendHom L U) = baseChangeSpan L U := by
  rw [extendHom, LinearMap.range_liftBaseChange]
  congr 1
  ext
  simp

/-- If `r` is composition with `e` on `U`, its extension of scalars is composition with that of
`e`. -/
private theorem extendHom_baseChange {U : Submodule k (W →ₗ[k] V)} {r : U →ₗ[k] U}
    {e : Module.End k W} (hr : ∀ u, (r u).val = u.val ∘ₗ e) (x : L ⊗[k] U) :
    extendHom L U (r.baseChange L x) = extendHom L U x ∘ₗ e.baseChange L := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy, LinearMap.add_comp]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, extendHom_tmul, extendHom_tmul, hr, LinearMap.baseChange_comp,
      LinearMap.smul_comp]

/-- Let an isomorphism `φ : L ⊗ W ≃ L ⊗ V` be a combination of extensions of scalars of maps in `H`.
If all maps in `H` factor through `h : W → V`, then `h` is bijective. -/
private theorem bijective_of_forall_exists_eq_comp [Nontrivial L] [FiniteDimensional k V]
    [FiniteDimensional k W] (φ : L ⊗[k] W ≃ₗ[L] L ⊗[k] V) {H : Submodule k (W →ₗ[k] V)}
    (hφ : φ.toLinearMap ∈ baseChangeSpan L H)
    (h : W →ₗ[k] V) (hH : ∀ u ∈ H, ∃ e : W →ₗ[k] W, u = h ∘ₗ e) : Function.Bijective h := by
  obtain ⟨y, hy⟩ : φ.toLinearMap ∈
      LinearMap.range (LinearMap.llcomp L (L ⊗[k] W) _ _ (h.baseChange L)) := by
    refine Submodule.span_le.2 ?_ hφ
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨e, he⟩ := hH u hu
    exact ⟨e.baseChange L, (LinearMap.baseChange_comp ..).symm.trans
      (congrArg (LinearMap.baseChange L) he.symm)⟩
  have hs : Function.Surjective h := by
    have : Function.Surjective (h.baseChange L) := fun v ↦
      ⟨y (φ.symm v), (LinearMap.congr_fun hy (φ.symm v)).trans (φ.apply_symm_apply v)⟩
    exact (Module.FaithfullyFlat.lTensor_surjective_iff_surjective k L h).1 this
  have hd : finrank k W = finrank k V := by simpa using φ.finrank_eq
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 hs, hs⟩

/-- Let `E` be an algebra of endomorphisms of `W` and `H` a space of linear maps `W → V` stable
under composition with `E`. If over some nonzero `k`-algebra `L` an isomorphism `φ : W ≃ V` lies in
the span of `H`, and composition with `φ` identifies the spans of `E` and `H`, then `H` contains an
isomorphism. -/
private theorem exists_bijective_of_equiv_baseChange [Nontrivial L] [FiniteDimensional k V]
    [FiniteDimensional k W] (E : Subalgebra k (Module.End k W)) (H : Submodule k (W →ₗ[k] V))
    (hH : ∀ h ∈ H, ∀ e ∈ E, h ∘ₗ e ∈ H) (φ : L ⊗[k] W ≃ₗ[L] L ⊗[k] V)
    (hφ : ∀ e ∈ E, φ.toLinearMap ∘ₗ e.baseChange L ∈ baseChangeSpan L H)
    (hφ' : ∀ h ∈ H, φ.symm.toLinearMap ∘ₗ h.baseChange L ∈ baseChangeSpan L E.toSubmodule) :
    ∃ h ∈ H, Function.Bijective h := by
  -- `E` acts on `E` and on `H` on the right, by composition.
  let σ : Representation k Eᵐᵒᵖ E.toSubmodule :=
    { toFun e := LinearMap.mulRight k e.unop
      map_one' := by ext; simp
      map_mul' _ _ := by ext; simp [mul_assoc] }
  let ρ : Representation k Eᵐᵒᵖ H :=
    { toFun e := (LinearMap.lcomp k V e.unop.val).restrict fun h hh ↦ hH h hh _ e.unop.property
      map_one' := rfl
      map_mul' _ _ := rfl }
  let jE := extendHom L E.toSubmodule
  let jH := extendHom L H
  let c : (L ⊗[k] W →ₗ[L] L ⊗[k] W) ≃ₗ[L] (L ⊗[k] W →ₗ[L] L ⊗[k] V) := .congrRight φ
  have hc : (LinearMap.range jE).map c.toLinearMap = LinearMap.range jH := by
    rw [range_extendHom, range_extendHom, Submodule.map_span]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
      exact hφ e he
    · rintro _ ⟨h, hh, rfl⟩
      rw [← Submodule.map_span]
      exact ⟨c.symm (h.baseChange L), hφ' h hh, c.apply_symm_apply _⟩
  -- Composition with `φ` is an isomorphism between the extensions of scalars of `E` and of `H`.
  let eE := LinearEquiv.ofInjective jE (extendHom_injective _)
  let eH := LinearEquiv.ofInjective jH (extendHom_injective _)
  let Θ : L ⊗[k] E.toSubmodule ≃ₗ[L] L ⊗[k] H := eE ≪≫ₗ c.ofSubmodules _ _ hc ≪≫ₗ eH.symm
  have hΘ (x) : jH (Θ x) = φ.toLinearMap ∘ₗ jE x :=
    congrArg Subtype.val (eH.apply_symm_apply _)
  obtain ⟨θ⟩ := nonempty_equiv_of_nonempty_equiv_baseChange (L := L) σ ρ
    ⟨.mk Θ fun e ↦ LinearMap.ext fun x ↦ extendHom_injective _ <| (hΘ _).trans <| by
      have h₁ : jE (σ.baseChange L e x) = jE x ∘ₗ e.unop.val.baseChange L := by
        rw [baseChange_apply]
        exact extendHom_baseChange (r := σ e) (fun _ ↦ rfl) x
      have h₂ : jH (ρ.baseChange L e (Θ x)) = jH (Θ x) ∘ₗ e.unop.val.baseChange L := by
        rw [baseChange_apply]
        exact extendHom_baseChange (r := ρ e) (fun _ ↦ rfl) (Θ x)
      rw [h₁]
      exact (h₂.trans (by rw [hΘ, LinearMap.comp_assoc])).symm⟩
  -- `H` is generated by the image `h` of `1`, so `φ` factors through `h`.
  let h := θ ⟨1, one_mem E⟩
  have hθ (u : H) : ∃ e : W →ₗ[k] W, u.val = h.val ∘ₗ e := by
    obtain ⟨e, rfl⟩ := θ.surjective u
    have := IntertwiningMap.isIntertwining _ _ θ.toIntertwiningMap
      (MulOpposite.op ⟨e.val, e.property⟩) ⟨1, one_mem E⟩
    have h₁ : σ (MulOpposite.op ⟨e.val, e.property⟩) ⟨1, one_mem E⟩ = e :=
      Subtype.ext (one_mul e.val)
    rw [h₁] at this
    exact ⟨e.val, congrArg Subtype.val this⟩
  exact ⟨h.val, h.property, bijective_of_forall_exists_eq_comp φ (LinearMap.comp_id φ.toLinearMap ▸
    LinearMap.baseChange_id (R := k) (A := L) (M := W) ▸ hφ 1 (one_mem E)) h.val
      fun u hu ↦ hθ ⟨u, hu⟩⟩

end FieldLemma

section Descent

/-- A combination over the residue field of `p` of extensions of scalars of maps in `U` is, up to a
nonzero scalar from `R`, the extension of scalars of a map in `U`. -/
private theorem exists_smul_eq_baseChange (p : Ideal R) [p.IsPrime] (U : Submodule R (W →ₗ[R] V))
    {x : p.ResidueField ⊗[R] W →ₗ[p.ResidueField] p.ResidueField ⊗[R] V}
    (hx : x ∈ baseChangeSpan p.ResidueField U) :
    ∃ s ∉ p, ∃ u ∈ U, algebraMap R p.ResidueField s • x = u.baseChange p.ResidueField := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨u, hu, rfl⟩ := hx; exact ⟨1, p.one_notMem, u, hu, by simp⟩
  | zero => exact ⟨1, p.one_notMem, 0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, u, hu, hsu⟩ := hx
    obtain ⟨t, ht, v, hv, htv⟩ := hy
    refine ⟨s * t, ‹p.IsPrime›.mul_notMem hs ht, t • u + s • v,
      add_mem (U.smul_mem _ hu) (U.smul_mem _ hv), ?_⟩
    rw [LinearMap.baseChange_add, LinearMap.baseChange_smul, LinearMap.baseChange_smul, ← hsu,
      ← htv, map_mul, smul_add, mul_smul, mul_smul, smul_comm, algebraMap_smul, algebraMap_smul,
      algebraMap_smul, algebraMap_smul]
  | smul c x _ hx =>
    obtain ⟨s, hs, u, hu, hsu⟩ := hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R ⧸ p) c
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hb' : b ∉ p := fun h ↦ nonZeroDivisors.ne_zero hb (Ideal.Quotient.eq_zero_iff_mem.2 h)
    have hb0 : algebraMap R p.ResidueField b ≠ 0 := by simpa using hb'
    refine ⟨b * s, ‹p.IsPrime›.mul_notMem hb' hs, a • u, U.smul_mem _ hu, ?_⟩
    rw [LinearMap.baseChange_smul, ← hsu, ← algebraMap_smul p.ResidueField a, smul_smul, smul_smul]
    congr 1
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, map_mul]
    field_simp

section Tower

-- Two `R`-algebras `κ` and `S`, later a residue field and a faithfully flat algebra, and an algebra
-- `L` over both.
variable (κ S L : Type*) [CommRing κ] [Algebra R κ] [CommRing S] [Algebra R S] [CommRing L]
  [Algebra κ L] [Algebra S L] [Algebra R L] [IsScalarTower R κ L] [IsScalarTower R S L]
  {X Y Z : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z]
  [Module R Z]

variable (R X) in
/-- The extensions of scalars of `X` from `R` to `L` through `κ` and through `S` agree. -/
private noncomputable def tower : L ⊗[κ] (κ ⊗[R] X) ≃ₗ[L] L ⊗[S] (S ⊗[R] X) :=
  AlgebraTensorModule.cancelBaseChange R κ L L X ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange R S L L X).symm

/-- An isomorphism `S ⊗ Y ≃ S ⊗ Z`, extended to `L` and read as an isomorphism between extensions of
scalars through `κ`. -/
private noncomputable def conj (φ : S ⊗[R] Y ≃ₗ[S] S ⊗[R] Z) :
    L ⊗[κ] (κ ⊗[R] Y) ≃ₗ[L] L ⊗[κ] (κ ⊗[R] Z) :=
  tower R κ S L Y ≪≫ₗ φ.baseChange S L _ _ ≪≫ₗ (tower R κ S L Z).symm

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
        (tower R κ S L Z).symm.toLinearMap ∘ₗ
          (φ.toLinearMap ∘ₗ u.baseChange S).baseChange L ∘ₗ (tower R κ S L X).toLinearMap := by
      ext x
      simp [conj, tower]
    refine Eq.subst (motive := (· ∈ _)) key.symm ?_
    generalize φ.toLinearMap ∘ₗ u.baseChange S = x, h u hu = hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      refine Submodule.subset_span ⟨_, Submodule.subset_span ⟨u, hu, rfl⟩, ?_⟩
      ext w
      simp [tower]
    | zero => simp
    | add x y _ _ hx hy =>
      rw [LinearMap.baseChange_add, LinearMap.add_comp, LinearMap.comp_add]
      exact add_mem hx hy
    | smul c x _ hx =>
      have : (c • x).baseChange L = algebraMap S L c • x.baseChange L := by
        ext w
        simp [TensorProduct.smul_tmul']
      rw [this, LinearMap.smul_comp, LinearMap.comp_smul]
      exact Submodule.smul_mem _ _ hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [LinearMap.baseChange_add, LinearMap.comp_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [LinearMap.baseChange_smul, LinearMap.comp_smul, ← algebraMap_smul L c]
    exact Submodule.smul_mem _ _ hx

end Tower

/-- A surjective map between finite modules which become isomorphic, by any isomorphism, over a
faithfully flat algebra is bijective. -/
private theorem bijective_of_surjective_of_equiv_baseChange (S : Type*) [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [Module.Finite R W] (φ : S ⊗[R] W ≃ₗ[S] S ⊗[R] V)
    (u : W →ₗ[R] V) (hu : Function.Surjective u) : Function.Bijective u := by
  refine ⟨(Module.FaithfullyFlat.lTensor_injective_iff_injective R S u).1 ?_, hu⟩
  have h : Function.Injective (φ.symm.toLinearMap ∘ₗ u.baseChange S) :=
    OrzechProperty.injective_of_surjective_endomorphism _
      (φ.symm.surjective.comp (LinearMap.lTensor_surjective S hu))
  exact .of_comp h

/-- A map to a finite module which is surjective over the residue field of `p` is surjective over a
basic open neighbourhood of `p`. -/
private theorem exists_surjective_baseChange_away [Module.Finite R V] (p : Ideal R) [p.IsPrime]
    (u : W →ₗ[R] V) (hu : Function.Surjective (u.baseChange p.ResidueField)) :
    ∃ f ∉ p, Function.Surjective (u.baseChange (Localization.Away f)) := by
  let C := V ⧸ LinearMap.range u
  have h : ⟨p, ‹_›⟩ ∉ Module.support R C := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
      not_nontrivial_iff_subsingleton]
    have h := lTensor_exact p.ResidueField (LinearMap.exact_map_mkQ_range u)
      (Submodule.mkQ_surjective _)
    refine ⟨fun x y ↦ ?_⟩
    have h0 (x : p.ResidueField ⊗[R] C) : x = 0 := by
      obtain ⟨v, rfl⟩ := LinearMap.lTensor_surjective p.ResidueField (Submodule.mkQ_surjective _) x
      exact (h v).2 (hu v)
    rw [h0 x, h0 y]
  rw [Module.mem_support_iff_of_finite, not_le_iff_exists_mem_notMem] at h
  obtain ⟨f, hf, hfp⟩ := h
  refine ⟨f, hfp, LinearMap.baseChange_surjective_of_isTorsion'_coker (S := .powers f) u ?_ ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit f).pow n
  · exact fun {x} ↦ ⟨⟨f, Submonoid.mem_powers f⟩, Module.mem_annihilator.1 hf x⟩

/-- If the pairs `(ρ t, σ t)` for `t ∈ T` span all pairs `(ρ g, σ g)`, a map is an intertwining map
as soon as it commutes with the elements of `T`. -/
private theorem isIntertwiningMap_of_forall_mem_span {T : Set G}
    (hT : ∀ g, (ρ g, σ g) ∈ Submodule.span R ((fun t ↦ (ρ t, σ t)) '' T)) (f : V →ₗ[R] W)
    (hf : ∀ t ∈ T, f ∘ₗ ρ t = σ t ∘ₗ f) : ρ.IsIntertwiningMap σ f := by
  refine ⟨fun g ↦ LinearMap.congr_fun (?_ : f ∘ₗ ρ g = σ g ∘ₗ f)⟩
  have h : Submodule.span R ((fun t ↦ (ρ t, σ t)) '' T) ≤ LinearMap.eqLocus
      (LinearMap.llcomp R V V W f ∘ₗ .fst R _ _) (LinearMap.lcomp R W f ∘ₗ .snd R _ _) := by
    rw [Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    exact hf t ht
  exact h (hT g)

/-- Stability under composition passes to the spans of the extensions of scalars. -/
private theorem comp_mem_span_baseChange (κ : Type*) [CommRing κ] [Algebra R κ]
    {UE : Submodule R (Module.End R W)} {UH : Submodule R (W →ₗ[R] V)}
    (hU : ∀ h ∈ UH, ∀ e ∈ UE, h ∘ₗ e ∈ UH) :
    ∀ h ∈ baseChangeSpan κ UH, ∀ e ∈ baseChangeSpan κ UE, h ∘ₗ e ∈ baseChangeSpan κ UH := by
  intro h hh e he
  refine Submodule.span_induction₂ (p := fun h e _ _ ↦ h ∘ₗ e ∈ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he
  · rintro _ _ ⟨h, hh, rfl⟩ ⟨e, he, rfl⟩
    exact Submodule.subset_span ⟨h ∘ₗ e, hU h hh e he, LinearMap.baseChange_comp ..⟩
  · simp
  · simp
  · intro x y z _ _ _ hx hy
    rw [LinearMap.add_comp]
    exact add_mem hx hy
  · intro x y z _ _ _ hx hy
    rw [LinearMap.comp_add]
    exact add_mem hx hy
  · intro r x y _ _ hx
    rw [LinearMap.smul_comp]
    exact Submodule.smul_mem _ _ hx
  · intro r x y _ _ hx
    rw [LinearMap.comp_smul]
    exact Submodule.smul_mem _ _ hx

/-- If finitely many of the pairs `(ρ g, σ g)` span all of them, the intertwiners between flat
extensions of scalars are linear combinations of extensions of scalars of intertwiners. -/
private theorem toLinearMap_mem_span (S : Type*) [CommRing S] [Algebra R S] [Module.Flat R S]
    [Module.FinitePresentation R V] {T : Set G} (hT : T.Finite)
    (hG : ∀ g, (ρ g, σ g) ∈ Submodule.span R ((fun t ↦ (ρ t, σ t)) '' T))
    (F : IntertwiningMap (ρ.baseChange S) (σ.baseChange S)) :
    F.toLinearMap ∈ baseChangeSpan S (LinearMap.range (IntertwiningMap.toLinearMapl ρ σ)) := by
  obtain ⟨x, rfl⟩ := (intertwiningMapBaseChangeEquivOfFlat hT
    (isIntertwiningMap_of_forall_mem_span hG)).surjective F
  induction x with
  | tmul a f =>
    rw [intertwiningMapBaseChangeEquivOfFlat_tmul, IntertwiningMap.toLinearMap_smul,
      IntertwiningMap.toLinearMap_baseChange]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨f, rfl⟩, rfl⟩)
  | add x y hx hy =>
    rw [map_add, ← IntertwiningMap.toLinearMapl_apply, map_add]
    exact add_mem hx hy

/-- Representations which become isomorphic over a faithfully flat algebra have an intertwiner
which is an isomorphism over the residue field of a given prime. -/
private theorem exists_bijective_baseChange_residueField (S : Type*) [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [Module.Finite R V] [Module.FinitePresentation R W] {T : Set G}
    (hT : T.Finite) (hG : ∀ g, (ρ g, σ g) ∈ Submodule.span R ((fun t ↦ (ρ t, σ t)) '' T))
    (e : (ρ.baseChange S).Equiv (σ.baseChange S)) (p : Ideal R) [p.IsPrime] :
    ∃ u : IntertwiningMap σ ρ, Function.Bijective (u.toLinearMap.baseChange p.ResidueField) := by
  have hσρ (g) : (σ g, ρ g) ∈ Submodule.span R ((fun t ↦ (σ t, ρ t)) '' T) := by
    have := Submodule.mem_map_of_mem (f := (LinearEquiv.prodComm R _ _).toLinearMap) (hG g)
    rwa [Submodule.map_span, Set.image_image] at this
  have hσσ (g) : (σ g, σ g) ∈ Submodule.span R ((fun t ↦ (σ t, σ t)) '' T) := by
    have := Submodule.mem_map_of_mem (f := (LinearMap.snd R _ _).prod (.snd R _ _)) (hG g)
    rwa [Submodule.map_span, Set.image_image] at this
  let κ := p.ResidueField
  let L := κ ⊗[R] S
  let : Algebra S L := Algebra.TensorProduct.rightAlgebra
  -- The spaces of intertwiners `σ → σ` and `σ → ρ`, and their spans over the residue field.
  let U := LinearMap.range (IntertwiningMap.toLinearMapl σ σ)
  let U' := LinearMap.range (IntertwiningMap.toLinearMapl σ ρ)
  let E : Subalgebra κ (Module.End κ (κ ⊗[R] W)) := (baseChangeSpan κ U).toSubalgebra
    (Submodule.subset_span ⟨_, ⟨.id σ, rfl⟩, LinearMap.baseChange_id⟩) fun x y hx hy ↦
      comp_mem_span_baseChange κ (UE := U) (UH := U)
        (by rintro _ ⟨h, rfl⟩ _ ⟨e, rfl⟩; exact ⟨h.comp e, rfl⟩) x hx y hy
  obtain ⟨h, hh, hbij⟩ := exists_bijective_of_equiv_baseChange (L := L) E (baseChangeSpan κ U')
    (comp_mem_span_baseChange κ (by rintro _ ⟨h, rfl⟩ _ ⟨e, rfl⟩; exact ⟨h.comp e, rfl⟩))
    (conj κ S L e.symm.toLinearEquiv)
    (conj_comp_mem_span κ S L e.symm.toLinearEquiv (by
      rintro _ ⟨u, rfl⟩
      have := toLinearMap_mem_span S hT hσρ (e.symm.toIntertwiningMap.comp (u.baseChange S))
      rwa [IntertwiningMap.comp_toLinearMap, IntertwiningMap.toLinearMap_baseChange] at this))
    (conj_comp_mem_span κ S L e.toLinearEquiv (by
      rintro _ ⟨u, rfl⟩
      have := toLinearMap_mem_span S hT hσσ (e.toIntertwiningMap.comp (u.baseChange S))
      rwa [IntertwiningMap.comp_toLinearMap, IntertwiningMap.toLinearMap_baseChange] at this))
  -- Up to a scalar, `h` comes from an intertwiner over `R`.
  obtain ⟨s, hs, _, ⟨u, rfl⟩, hsu⟩ := exists_smul_eq_baseChange p U' hh
  have hs : algebraMap R κ s ≠ 0 := by simpa [κ] using hs
  rw [IntertwiningMap.toLinearMapl_apply] at hsu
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
  obtain ⟨f, hfp, hf⟩ := exists_surjective_baseChange_away p u.toLinearMap hu.surjective
  let A := Localization.Away f
  let B := A ⊗[R] S
  let : Algebra S B := Algebra.TensorProduct.rightAlgebra
  refine ⟨f, hfp, ⟨((u.baseChange A).ofBijective ?_).symm⟩⟩
  rw [← IntertwiningMap.coe_toLinearMap, IntertwiningMap.toLinearMap_baseChange]
  exact bijective_of_surjective_of_equiv_baseChange B (conj A S B e.symm.toLinearEquiv) _ hf

/-- Locally isomorphic representations become isomorphic over a faithfully flat algebra: a finite
product of localizations. -/
theorem exists_faithfullyFlat_nonempty_equiv_baseChange {R : Type u} [CommRing R] [Module R V]
    [Module R W] {ρ : Representation R G V} {σ : Representation R G W}
    (h : ρ.IsLocallyIsomorphic σ) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S), Module.FaithfullyFlat R S ∧
      Nonempty ((ρ.baseChange S).Equiv (σ.baseChange S)) := by
  obtain ⟨t, ht, hff⟩ := TauCeti.exists_finset_faithfullyFlat_pi_localizationAway
    (P := fun s : R ↦ Nonempty ((ρ.baseChange (Localization.Away s)).Equiv
      (σ.baseChange (Localization.Away s)))) fun m hm ↦ h ⟨m, hm.isPrime⟩
  let S := ∀ s : t, Localization.Away s.val
  refine ⟨S, inferInstance, inferInstance, hff, ?_⟩
  let _ (s : t) : Algebra S (Localization.Away s.val) := (Pi.evalRingHom _ s).toAlgebra
  have (s : t) : IsScalarTower R S (Localization.Away s.val) := .of_algebraMap_eq fun _ ↦ rfl
  refine nonempty_equiv_of_forall_nonempty_equiv_baseChange (R := S)
    (A := fun s : t ↦ Localization.Away s.val) Function.bijective_id fun s ↦ ?_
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
