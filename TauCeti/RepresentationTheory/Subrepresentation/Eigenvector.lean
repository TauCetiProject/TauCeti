/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Subrepresentation.Semisimple
import Mathlib.RingTheory.Jacobson.Semiprimary
import TauCeti.RepresentationTheory.LinearCharacter.Extension

/-!
# Common eigenvectors and semisimplicity

A representation spanned by common eigenvectors of all the operators `ρ g` is semisimple: it is
the sum of the lines through those eigenvectors, which are irreducible subrepresentations
(`Representation.isSemisimpleRepresentation_of_span_eq_top`). Conversely, a finite-dimensional
semisimple representation of a commutative monoid over an algebraically closed field has a basis
of common eigenvectors (`Representation.exists_basis_forall_apply_eq_smul`), because its
irreducible subrepresentations are lines
(`Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative`).

An irreducible representation with a nonzero common eigenvector is a line, since the line through
it is a nonzero subrepresentation. It suffices that the vector is an eigenvector of a set of
generators: the elements of a monoid having a given vector as an eigenvector form a submonoid, and
in a group they form the subgroup `Representation.eigenSubgroup`.

An eigenvector of a single operator `ρ g` need not span a subrepresentation. If `ρ` is semisimple,
however, some equivariant projection onto an irreducible subrepresentation does not vanish on it, so
the eigenvalues of `ρ g` are those of `g` on the irreducible subrepresentations
(`Representation.hasEigenvalue_iff_exists_isIrreducible`).

## Main definitions

* `Representation.lineSubrepresentation`: the line through a common eigenvector, as a
  subrepresentation.

## Main results

* `Representation.IsIrreducible.finrank_eq_one_of_forall_exists_apply_eq_smul`: an irreducible
  representation with a nonzero common eigenvector is one-dimensional.
* `Representation.IsIrreducible.finrank_eq_one_of_subsingleton`: so is an irreducible
  representation of a trivial monoid.
* `Representation.IsIrreducible.finrank_eq_one_of_mclosure_eq_top`,
  `Representation.IsIrreducible.finrank_eq_one_of_closure_eq_top`: it suffices that the vector is
  an eigenvector of a set of generators of the monoid, or of the group.
* `Representation.IsIrreducible.finrank_eq_one_of_sq_eq_one`: an irreducible representation of a
  group of exponent dividing two is a line, over any field and with no finiteness hypothesis.
* `Representation.isSemisimpleRepresentation_of_span_eq_top`: a representation spanned by common
  eigenvectors is semisimple.
* `Representation.span_setOf_forall_apply_eq_smul_eq_top`: a finite-dimensional semisimple
  representation of a commutative monoid over an algebraically closed field is spanned by common
  eigenvectors.
* `Representation.exists_basis_forall_apply_eq_smul`: such a representation has a basis of
  common eigenvectors.
* `Representation.hasEigenvalue_iff_exists_isIrreducible`: the eigenvalues of an operator of a
  semisimple representation are those on the irreducible subrepresentations.
-/

public section

namespace Representation

open Module
open scoped MonoidAlgebra

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-! ### Lines through common eigenvectors -/

/-- The line through a common eigenvector `v` of the operators `ρ g`, as a subrepresentation. -/
def lineSubrepresentation (v : V) (hv : ∀ g, ∃ c : k, ρ g v = c • v) : Subrepresentation ρ where
  toSubmodule := k ∙ v
  apply_mem_toSubmodule g w hw := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    obtain ⟨c, hc⟩ := hv g
    rw [map_smul, hc, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

/-- The subspace carried by the line through `v` is the span of `v`. -/
@[simp]
theorem toSubmodule_lineSubrepresentation (v : V) (hv : ∀ g, ∃ c : k, ρ g v = c • v) :
    (lineSubrepresentation ρ v hv).toSubmodule = k ∙ v :=
  (rfl)

/-- A vector lies in the line through `v` exactly when it is a multiple of `v`. -/
@[simp]
theorem mem_lineSubrepresentation {v : V} {hv : ∀ g, ∃ c : k, ρ g v = c • v} {w : V} :
    w ∈ lineSubrepresentation ρ v hv ↔ w ∈ k ∙ v := by
  rw [← Subrepresentation.mem_toSubmodule, toSubmodule_lineSubrepresentation]

/-- The line through a nonzero common eigenvector is a minimal nonzero subrepresentation. -/
theorem isAtom_lineSubrepresentation {v : V} (hv : ∀ g, ∃ c : k, ρ g v = c • v) (hv0 : v ≠ 0) :
    IsAtom (lineSubrepresentation ρ v hv) := by
  have hline : IsAtom (k ∙ v) :=
    Submodule.isAtom_iff_finrank_eq_one.2 (finrank_span_singleton hv0)
  refine ⟨fun h ↦ hline.1 ?_, fun τ hτ ↦ ?_⟩
  · rw [← toSubmodule_lineSubrepresentation ρ v hv, h, Subrepresentation.toSubmodule_bot]
  · have hlt : τ.toSubmodule < k ∙ v := by
      rw [← toSubmodule_lineSubrepresentation ρ v hv]
      exact Subrepresentation.toSubmodule_lt_toSubmodule.2 hτ
    exact Subrepresentation.toSubmodule_injective (hline.2 _ hlt)

omit ρ in
/-- **An irreducible representation with a nonzero common eigenvector is a line**: the line
through it is a nonzero subrepresentation, hence everything. -/
theorem IsIrreducible.finrank_eq_one_of_forall_exists_apply_eq_smul {ρ : Representation k G V}
    (h : ρ.IsIrreducible) {v : V} (hv0 : v ≠ 0) (hv : ∀ g, ∃ c : k, ρ g v = c • v) :
    finrank k V = 1 := by
  have hline : lineSubrepresentation ρ v hv = ⊤ :=
    (eq_bot_or_eq_top _).resolve_left (isAtom_lineSubrepresentation ρ hv hv0).1
  refine (finrank_eq_one_iff_of_ne_zero v hv0).2 ?_
  rw [← toSubmodule_lineSubrepresentation ρ v hv, hline, Subrepresentation.toSubmodule_top]

omit ρ in
/-- An irreducible representation of a trivial monoid is one-dimensional. -/
theorem IsIrreducible.finrank_eq_one_of_subsingleton [Subsingleton G] {ρ : Representation k G V}
    (h : ρ.IsIrreducible) : finrank k V = 1 := by
  have := h.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact h.finrank_eq_one_of_forall_exists_apply_eq_smul hv
    fun g ↦ ⟨1, by simp [Subsingleton.elim g 1]⟩

omit ρ in
/-- **An irreducible representation in which the generators have a common eigenvector is a
line.** If a nonzero vector `v` is an eigenvector of `ρ s` for every `s` in a set generating the
monoid `G`, it is an eigenvector of every `ρ g`, since the elements having `v` as an eigenvector
form a submonoid (`Representation.IsIrreducible.finrank_eq_one_of_forall_exists_apply_eq_smul`). -/
theorem IsIrreducible.finrank_eq_one_of_mclosure_eq_top {ρ : Representation k G V}
    (h : ρ.IsIrreducible) {S : Set G} (hS : Submonoid.closure S = ⊤) {v : V} (hv0 : v ≠ 0)
    (hv : ∀ s ∈ S, ∃ c : k, ρ s v = c • v) : finrank k V = 1 := by
  let M : Submonoid G :=
    { carrier := {g | ∃ c : k, ρ g v = c • v}
      mul_mem' := by
        rintro g g' ⟨c, hc⟩ ⟨c', hc'⟩
        exact ⟨c' * c, by rw [map_mul, mul_apply_eq_comp, hc', map_smul, hc, smul_smul]⟩
      one_mem' := ⟨1, by rw [map_one, one_apply_eq_self, one_smul]⟩ }
  exact h.finrank_eq_one_of_forall_exists_apply_eq_smul hv0 fun g ↦
    (Submonoid.closure_le (S := M)).2 hv (hS ▸ Submonoid.mem_top g)

/-- **An irreducible representation in which the group generators have a common eigenvector is a
line.** If a nonzero vector `v` is an eigenvector of `ρ s` for every `s` in a set `S` generating
the group `H`, the subgroup `ρ.eigenSubgroup v` contains `S`, hence is everything
(`Representation.IsIrreducible.finrank_eq_one_of_forall_exists_apply_eq_smul`). -/
theorem IsIrreducible.finrank_eq_one_of_closure_eq_top {H : Type*} [Group H]
    {ρ : Representation k H V} (h : ρ.IsIrreducible) {S : Set H} (hS : Subgroup.closure S = ⊤)
    {v : V} (hv0 : v ≠ 0) (hv : ∀ s ∈ S, ∃ c : k, ρ s v = c • v) : finrank k V = 1 := by
  have hle : Subgroup.closure S ≤ ρ.eigenSubgroup v :=
    (Subgroup.closure_le _).2 fun s hs ↦ ρ.mem_eigenSubgroup_iff_exists_smul.2 (hv s hs)
  exact h.finrank_eq_one_of_forall_exists_apply_eq_smul hv0 fun g ↦
    ρ.mem_eigenSubgroup_iff_exists_smul.1 (hle (hS ▸ Subgroup.mem_top g))

/-- **Irreducible representations of groups of exponent two are lines**, over any field and with no
finiteness hypothesis: every element acts as `1` or as `-1`. -/
theorem IsIrreducible.finrank_eq_one_of_sq_eq_one {H : Type*} [Group H] {ρ : Representation k H V}
    (h : ρ.IsIrreducible) (hH : ∀ g : H, g ^ 2 = 1) : finrank k V = 1 := by
  have := h.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine h.finrank_eq_one_of_forall_exists_apply_eq_smul hv fun g ↦ ?_
  have hcomm (g' : H) : Commute g g' :=
    .of_orderOf_dvd_two (fun g ↦ orderOf_dvd_of_pow_eq_one (hH g)) g g'
  rcases h.eq_one_or_eq_neg_one_of_commute_of_mul_self_eq_one (fun g' ↦ ((hcomm g').map ρ).eq)
    (by rw [← map_mul, ← sq, hH, map_one]) with hg | hg
  · exact ⟨1, by simp [hg]⟩
  · exact ⟨-1, by simp [hg]⟩

/-- **A representation spanned by common eigenvectors is semisimple**: it is the sum of the lines
through them, which are irreducible subrepresentations. -/
theorem isSemisimpleRepresentation_of_span_eq_top {S : Set V}
    (hS : ∀ v ∈ S, ∀ g, ∃ c : k, ρ g v = c • v) (hspan : Submodule.span k S = ⊤) :
    ρ.IsSemisimpleRepresentation := by
  refine isSemisimpleRepresentation_iff_iSup_atoms_eq_top.2 (eq_top_iff.2 ?_)
  rw [← hspan, Submodule.span_le]
  intro v hv
  by_cases hv0 : v = 0
  · rw [hv0]
    exact zero_mem _
  refine Submodule.mem_iSup_of_mem ⟨_, isAtom_lineSubrepresentation ρ (hS v hv) hv0⟩ ?_
  rw [toSubmodule_lineSubrepresentation]
  exact Submodule.mem_span_singleton_self v

/-! ### Eigenvalues of one operator -/

omit ρ in
/-- An operator `ρ g` of a semisimple representation, possibly of infinite dimension, has exactly
the eigenvalues of `g` on the irreducible subrepresentations. -/
theorem hasEigenvalue_iff_exists_isIrreducible {ρ : Representation k G V}
    [ρ.IsSemisimpleRepresentation] {g : G} {α : k} :
    End.HasEigenvalue (ρ g) α ↔ ∃ τ : Subrepresentation ρ,
      τ.toRepresentation.IsIrreducible ∧ End.HasEigenvalue (τ.toRepresentation g) α := by
  refine ⟨fun h ↦ ?_, fun ⟨τ, _, h⟩ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    -- Some maximal subrepresentation `C` does not contain `v`. Project onto a complement of `C`.
    obtain ⟨C, hC, hvC⟩ : ∃ C : Subrepresentation ρ, IsCoatom C ∧ v ∉ C := by
      have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp ‹_›
      have hv0 : ρ.asModuleEquiv.symm v ∉ jacobson k[G] ρ.asModule := by
        rw [IsSemisimpleModule.jacobson_eq_bot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff]
        exact hv.2
      obtain ⟨m, hm, hvm⟩ : ∃ m : Submodule k[G] ρ.asModule,
          IsCoatom m ∧ ρ.asModuleEquiv.symm v ∉ m := by
        simpa [jacobson, Submodule.mem_sInf] using hv0
      obtain ⟨C, rfl⟩ := Subrepresentation.subrepresentationSubmoduleOrderIso.surjective m
      rw [Subrepresentation.subrepresentationSubmoduleOrderIso_apply] at hvm
      -- `ρ.asModule` is a type synonym of `V`, and `ρ.asModuleEquiv` is the identity map between
      -- them. So `ρ.asModuleEquiv.symm v` is `v` by definition, and `hvm` says that `v ∉ C`.
      exact ⟨C, (OrderIso.isCoatom_iff _ C).1 hm, fun h ↦
        hvm ((Subrepresentation.mem_asSubmodule_iff (σ := C) (v := v)).2 h)⟩
    obtain ⟨τ, hτ⟩ := exists_isCompl C
    have hc := Subrepresentation.isCompl_toSubmodule.2 hτ.symm
    refine ⟨τ, isIrreducible_toRepresentation_of_isAtom (hτ.symm.isAtom_iff_isCoatom.2 hC),
      End.hasEigenvalue_of_hasEigenvector (x := τ.toSubmodule.projectionOnto C.toSubmodule hc v)
        ⟨End.mem_eigenspace_iff.2 ?_, fun h0 ↦
          hvC ((Submodule.projectionOnto_apply_eq_zero_iff hc).1 h0)⟩⟩
    rw [← (Subrepresentation.isIntertwiningMap_projectionOnto hτ.symm).isIntertwining,
      hv.apply_eq_smul, map_smul]
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    refine End.hasEigenvalue_of_hasEigenvector (x := (v : V))
      ⟨End.mem_eigenspace_iff.2 ?_, fun h0 ↦ hv.2 (Subtype.ext h0)⟩
    simpa using congrArg Subtype.val hv.apply_eq_smul

/-! ### Eigenbases of semisimple representations of commutative monoids -/

variable [IsMulCommutative G] [IsAlgClosed k] [FiniteDimensional k V]

/-- **A semisimple representation of a commutative monoid is spanned by common eigenvectors**,
over an algebraically closed field and in finite dimension: its irreducible subrepresentations are
lines. -/
theorem span_setOf_forall_apply_eq_smul_eq_top [ρ.IsSemisimpleRepresentation] :
    Submodule.span k {v : V | ∀ g, ∃ c : k, ρ g v = c • v} = ⊤ := by
  -- Every irreducible subrepresentation is a line, so every vector of it is a common eigenvector.
  refine eq_top_iff.2 ((isSemisimpleRepresentation_iff_iSup_atoms_eq_top.1 ‹_›).ge.trans
    (iSup_le fun σ w hw ↦ Submodule.subset_span fun g ↦ ?_))
  have := isIrreducible_toRepresentation_of_isAtom σ.property
  obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one
    (IsIrreducible.finrank_eq_one_of_isMulCommutative σ.val.toRepresentation)
    (σ.val.toRepresentation g)
  have h := LinearMap.congr_fun hc ⟨w, hw⟩
  rw [LinearMap.smul_apply, LinearMap.id_apply, Subrepresentation.toRepresentation_apply_coe,
    Submodule.coe_smul] at h
  exact ⟨c, h⟩

/-- **An eigenbasis of a semisimple representation of a commutative monoid**, over an
algebraically closed field and in finite dimension: a basis of common eigenvectors of the
operators `ρ g`. -/
theorem exists_basis_forall_apply_eq_smul [ρ.IsSemisimpleRepresentation] :
    ∃ (s : Set V) (b : Basis s k V), ∀ i g, ∃ c : k, ρ g (b i) = c • b i :=
  ⟨_, Basis.ofSpan (span_setOf_forall_apply_eq_smul_eq_top ρ).ge,
    fun i ↦ Basis.ofSpan_subset _ ⟨i, rfl⟩⟩

end Representation
