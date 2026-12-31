/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.Charpoly
public import TauCeti.RepresentationTheory.OfModule
public import TauCeti.RingTheory.CompositionSeries.Semisimplification.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation.Quotient
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# The semisimplification of a representation

For a finite-dimensional representation `ρ` of a monoid `G` on `V` over a field `k`, the
semisimplification `V^ss` is the direct sum of the Jordan-Hölder factors of `V`, the
semisimplification `TauCeti.semisimplification k[G] ρ.asModule` of the `k[G]`-module attached to
`ρ`. This file equips it with its representation `ρ.semisimplification` of `G`, through
`Representation.ofModule'`, and records its basic properties: it is semisimple, it is equivalent to
`ρ` exactly when `ρ` is semisimple, and every `g ∈ G` has the same characteristic polynomial, trace
and determinant on `V^ss` as on `V`.

## Main declarations

* `Representation.semisimplification ρ`: the representation of `G` on `V^ss`.
* `Representation.isSemisimpleRepresentation_semisimplification`: `V^ss` is semisimple.
* `Representation.nonempty_equiv_semisimplification_iff`: `V^ss ≅ V` exactly when `ρ` is
  semisimple.
* `Representation.finrank_semisimplification`: `V^ss` has the dimension of `V`.
* `Representation.isNilpotent_semisimplification_apply_sub_one_iff`: `g` acts unipotently on
  `V^ss` exactly when it does on `V`.
* `Representation.charpoly_semisimplification_apply`,
  `Representation.trace_semisimplification_apply`, `Representation.char_semisimplification`,
  `Representation.det_semisimplification_apply`: `V^ss` and `V` have the same characteristic
  polynomials, traces, characters and determinants.
* `Representation.hasEigenvalue_iff_exists_isIrreducible_semisimplification`: the eigenvalues of
  `ρ g` are those of `g` on the irreducible subrepresentations of `V^ss`.
* `Representation.nonempty_equiv_semisimplification_semisimplification`: `(V^ss)^ss ≅ V^ss`.
* `Representation.nonempty_equiv_semisimplification_of_equiv`: equivalent representations have
  equivalent semisimplifications.
* `Representation.nonempty_equiv_semisimplification_prod_of_exact`: for a short exact sequence
  `0 → U → V → X → 0` of representations, `V^ss ≅ U^ss ⊕ X^ss`.
* `Subrepresentation.nonempty_equiv_semisimplification_prod_quotient`: for a subrepresentation
  `W` of `V`, `V^ss ≅ W^ss ⊕ (V/W)^ss`.
-/

public section

open scoped MonoidAlgebra

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (ρ : Representation k G V)

/-- The **semisimplification** of a finite-dimensional representation: the representation of `G`
on the direct sum `V^ss` of the Jordan-Hölder factors of `V`, read off the `k[G]`-module
semisimplification of `ρ.asModule`. -/
noncomputable def semisimplification :
    Representation k G (TauCeti.semisimplification k[G] ρ.asModule) :=
  ofModule' (TauCeti.semisimplification k[G] ρ.asModule)

theorem semisimplification_def :
    ρ.semisimplification = ofModule' (TauCeti.semisimplification k[G] ρ.asModule) :=
  (rfl)

/-- A group element acts on `V^ss` through the corresponding basis element of `k[G]`. -/
@[simp]
theorem semisimplification_apply (g : G) (x : TauCeti.semisimplification k[G] ρ.asModule) :
    ρ.semisimplification g x = MonoidAlgebra.single g (1 : k) • x :=
  TauCeti.Representation.ofModule'_apply _ g x

/-- The action of `g` on `V^ss` is the action of the basis element `MonoidAlgebra.of k G g` of
`k[G]` on the module semisimplification, as a `k`-linear map. This links `ρ.semisimplification` to
the module-level API of `TauCeti.semisimplification`. -/
theorem semisimplification_apply_eq_lsmul (g : G) :
    ρ.semisimplification g =
      Algebra.lsmul k k (TauCeti.semisimplification k[G] ρ.asModule) (MonoidAlgebra.of k G g) := by
  ext x
  rw [semisimplification_apply, Algebra.lsmul_coe, MonoidAlgebra.of_apply]

/-- The `k[G]`-module attached to `ρ.semisimplification` is the semisimplification of the module
attached to `ρ`. -/
noncomputable def semisimplificationAsModuleEquiv :
    ρ.semisimplification.asModule ≃ₗ[k[G]] TauCeti.semisimplification k[G] ρ.asModule :=
  TauCeti.Representation.ofModule'AsModuleEquiv _

/-- `Representation.semisimplificationAsModuleEquiv` is the identity map of the underlying type. -/
@[simp]
theorem semisimplificationAsModuleEquiv_apply (x : ρ.semisimplification.asModule) :
    ρ.semisimplificationAsModuleEquiv x = x :=
  TauCeti.Representation.ofModule'AsModuleEquiv_apply _ x

/-- The inverse of `Representation.semisimplificationAsModuleEquiv` is the identity map of the
underlying type. -/
@[simp]
theorem semisimplificationAsModuleEquiv_symm_apply
    (x : TauCeti.semisimplification k[G] ρ.asModule) :
    ρ.semisimplificationAsModuleEquiv.symm x = x :=
  (LinearEquiv.symm_apply_eq _).mpr (semisimplificationAsModuleEquiv_apply ..).symm

/-- **The semisimplification is semisimple.** -/
instance isSemisimpleRepresentation_semisimplification :
    ρ.semisimplification.IsSemisimpleRepresentation :=
  (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr
    (IsSemisimpleModule.congr ρ.semisimplificationAsModuleEquiv)

/-- **`V^ss ≅ V` exactly when `ρ` is semisimple.** -/
theorem nonempty_equiv_semisimplification_iff :
    Nonempty (ρ.semisimplification.Equiv ρ) ↔ ρ.IsSemisimpleRepresentation := by
  refine ⟨fun ⟨e⟩ ↦ e.toIntertwiningMap.isSemisimpleRepresentation_of_surjective
    e.toLinearEquiv.surjective, fun h ↦ ?_⟩
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp h
  obtain ⟨e⟩ := TauCeti.nonempty_linearEquiv_semisimplification_of_isSemisimpleModule
    (R := k[G]) (M := ρ.asModule)
  exact ⟨TauCeti.Representation.equivOfAsModuleLinearEquiv
    (ρ.semisimplificationAsModuleEquiv ≪≫ₗ e)⟩

/-- **The semisimplification has the characteristic polynomials of `ρ`**: every `g ∈ G` has the
same characteristic polynomial on `V^ss` as on `V`. -/
@[simp]
theorem charpoly_semisimplification_apply (g : G) :
    (ρ.semisimplification g).charpoly = (ρ g).charpoly := by
  rw [semisimplification_apply_eq_lsmul, ← charpoly_lsmul_asModule_of ρ g,
    TauCeti.charpoly_lsmul_semisimplification]

omit [FiniteDimensional k V] in
/-- An operator `ρ g` of a semisimple representation, possibly of infinite dimension, has exactly
the eigenvalues of `g` on the irreducible subrepresentations. -/
theorem hasEigenvalue_iff_exists_isIrreducible [ρ.IsSemisimpleRepresentation] {g : G} {α : k} :
    Module.End.HasEigenvalue (ρ g) α ↔ ∃ τ : Subrepresentation ρ,
      τ.toRepresentation.IsIrreducible ∧ Module.End.HasEigenvalue (τ.toRepresentation g) α := by
  refine ⟨fun h ↦ ?_, fun ⟨τ, _, h⟩ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    by_contra! hτ
    -- Every equivariant projection onto an irreducible `τ` takes `v` to an eigenvector or to `0`.
    let N : Subrepresentation ρ :=
      { toSubmodule := ⨅ (τ : Subrepresentation ρ) (_ : IsAtom τ) (P : V →ₗ[k] τ.toSubmodule)
          (_ : ∀ g w, (P (ρ g w) : V) = ρ g (P w)), LinearMap.ker P
        apply_mem_toSubmodule := fun g w hw ↦ by
          simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hw ⊢
          exact fun τ hτ P hP ↦ Subtype.ext (by simp [hP, hw τ hτ P hP]) }
    have hvN : v ∈ N.toSubmodule := by
      simp only [N, Submodule.mem_iInf, LinearMap.mem_ker]
      refine fun τ hatom P hP ↦ by_contra fun hne ↦
        hτ τ (isIrreducible_toRepresentation_of_isAtom hatom)
          (Module.End.hasEigenvalue_of_hasEigenvector (x := P v)
            ⟨Module.End.mem_eigenspace_iff.2 (Subtype.ext ?_), hne⟩)
      rw [Subrepresentation.coe_toRepresentation_apply, ← hP, hv.apply_eq_smul, map_smul]
    -- A nonzero `N` would contain an irreducible `τ`, on which the projection onto `τ` is nonzero.
    have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp ‹_›
    have : IsAtomic (Subrepresentation ρ) :=
      Subrepresentation.subrepresentationSubmoduleOrderIso.isAtomic_iff.2 inferInstance
    obtain ⟨τ, hatom, hle⟩ := (eq_bot_or_exists_atom_le N).resolve_left fun h0 ↦ hv.2 <| by
      simpa [h0] using hvN
    obtain ⟨P, hP, hPρ⟩ := τ.exists_equivariant_projection
    refine hatom.1 (Subrepresentation.toSubmodule_injective ?_)
    rw [Subrepresentation.toSubmodule_bot, eq_bot_iff]
    intro w hw
    have hw0 := Subrepresentation.toSubmodule_le_toSubmodule.2 hle hw
    simp only [N, Submodule.mem_iInf, LinearMap.mem_ker] at hw0
    simpa [hw0 τ hatom P hPρ] using (congrArg Subtype.val (hP ⟨w, hw⟩)).symm
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := (v : V))
      ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h0 ↦ hv.2 (Subtype.ext h0)⟩
    simpa using congrArg Subtype.val hv.apply_eq_smul

/-- The eigenvalues of `ρ g` are the eigenvalues of `g` on the irreducible constituents of `ρ`,
that is, on the irreducible subrepresentations of `V^ss`. -/
theorem hasEigenvalue_iff_exists_isIrreducible_semisimplification {g : G} {α : k} :
    Module.End.HasEigenvalue (ρ g) α ↔ ∃ τ : Subrepresentation ρ.semisimplification,
      τ.toRepresentation.IsIrreducible ∧ Module.End.HasEigenvalue (τ.toRepresentation g) α := by
  rw [← hasEigenvalue_iff_exists_isIrreducible, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_semisimplification_apply]

/-- Semisimplification preserves the dimension of the representation space. -/
@[simp]
theorem finrank_semisimplification :
    Module.finrank k (TauCeti.semisimplification k[G] ρ.asModule) = Module.finrank k V := by
  simpa only [LinearMap.charpoly_natDegree] using
    congrArg Polynomial.natDegree (ρ.charpoly_semisimplification_apply 1)

/-- The semisimplification has the traces of `ρ`. -/
@[simp]
theorem trace_semisimplification_apply (g : G) :
    LinearMap.trace k _ (ρ.semisimplification g) = LinearMap.trace k _ (ρ g) :=
  LinearMap.trace_eq_of_charpoly_eq (ρ.charpoly_semisimplification_apply g)

/-- The semisimplification has the character of `ρ`. -/
@[simp]
theorem char_semisimplification : ρ.semisimplification.character = ρ.character :=
  funext ρ.trace_semisimplification_apply

/-- The semisimplification has the determinants of `ρ`. -/
@[simp]
theorem det_semisimplification_apply (g : G) :
    LinearMap.det (ρ.semisimplification g) = LinearMap.det (ρ g) :=
  LinearMap.det_eq_of_charpoly_eq (ρ.charpoly_semisimplification_apply g)

/-- **Unipotence is read off the semisimplification**: `g` acts unipotently on `V^ss` exactly when
it acts unipotently on `V`, since the two actions have the same characteristic polynomial. -/
@[simp]
theorem isNilpotent_semisimplification_apply_sub_one_iff (g : G) :
    IsNilpotent (ρ.semisimplification g - 1) ↔ IsNilpotent (ρ g - 1) := by
  -- `f - 1` has characteristic polynomial `charpoly f (X + 1)`.
  have h₁ := (ρ.semisimplification g).charpoly_sub_smul 1
  have h₂ := (ρ g).charpoly_sub_smul 1
  rw [one_smul, charpoly_semisimplification_apply] at h₁
  rw [one_smul] at h₂
  rw [LinearMap.isNilpotent_iff_charpoly, LinearMap.isNilpotent_iff_charpoly, h₁, h₂,
    finrank_semisimplification]

/-- **The semisimplification is idempotent**: `(V^ss)^ss ≅ V^ss`. -/
theorem nonempty_equiv_semisimplification_semisimplification :
    Nonempty (ρ.semisimplification.semisimplification.Equiv ρ.semisimplification) :=
  ρ.semisimplification.nonempty_equiv_semisimplification_iff.mpr inferInstance

variable {ρ}

/-- An irreducible representation is equivalent to its semisimplification. -/
theorem nonempty_equiv_semisimplification_of_isIrreducible [ρ.IsIrreducible] :
    Nonempty (ρ.semisimplification.Equiv ρ) :=
  ρ.nonempty_equiv_semisimplification_iff.mpr inferInstance

section Exact

variable {U X : Type*} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  [AddCommGroup X] [Module k X] [FiniteDimensional k X]
  {σ : Representation k G U} {τ : Representation k G X}

/-- **Equivalent representations have equivalent semisimplifications.** -/
theorem nonempty_equiv_semisimplification_of_equiv (e : ρ.Equiv σ) :
    Nonempty (ρ.semisimplification.Equiv σ.semisimplification) :=
  let ⟨f⟩ := TauCeti.nonempty_linearEquiv_semisimplification_of_linearEquiv
    (TauCeti.Representation.asModuleLinearEquivOfEquiv e)
  ⟨TauCeti.Representation.equivOfAsModuleLinearEquiv
    (ρ.semisimplificationAsModuleEquiv ≪≫ₗ f ≪≫ₗ σ.semisimplificationAsModuleEquiv.symm)⟩

/-- **Semisimplification is additive in short exact sequences of representations**: for
intertwining maps `f : U → V` injective and `g : V → X` surjective with `range f = ker g`,
`V^ss ≅ U^ss ⊕ X^ss`. -/
theorem nonempty_equiv_semisimplification_prod_of_exact (f : IntertwiningMap σ ρ)
    (g : IntertwiningMap ρ τ) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) :
    Nonempty (ρ.semisimplification.Equiv (σ.semisimplification.prod τ.semisimplification)) :=
  let ⟨e⟩ := TauCeti.nonempty_linearEquiv_semisimplification_prod_of_exact
    (IntertwiningMap.equivLinearMapAsModule σ ρ f) (IntertwiningMap.equivLinearMapAsModule ρ τ g)
    hf hg hfg
  ⟨TauCeti.Representation.equivOfAsModuleLinearEquiv
    (ρ.semisimplificationAsModuleEquiv ≪≫ₗ e ≪≫ₗ
      (LinearEquiv.prodCongr σ.semisimplificationAsModuleEquiv.symm
        τ.semisimplificationAsModuleEquiv.symm ≪≫ₗ
        (σ.semisimplification.prodAsModuleEquiv τ.semisimplification).symm))⟩

end Exact

end Representation

namespace Subrepresentation

open Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {ρ : Representation k G V}

/-- **`V^ss ≅ W^ss ⊕ (V/W)^ss`** for a subrepresentation `W` of `V`. -/
theorem nonempty_equiv_semisimplification_prod_quotient (W : Subrepresentation ρ) :
    Nonempty (ρ.semisimplification.Equiv
      (W.toRepresentation.semisimplification.prod W.quotient.semisimplification)) :=
  nonempty_equiv_semisimplification_prod_of_exact W.subtype W.mkQ W.subtype_injective
    W.mkQ_surjective W.exact_subtype_mkQ

end Subrepresentation
