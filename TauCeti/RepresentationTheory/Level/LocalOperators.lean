/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.LinearAlgebra.End.Preserving
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import TauCeti.RepresentationTheory.Invariants

/-!
# Quotient actions on invariant spaces and polynomial stability

This file provides representation-theoretic infrastructure modelling the base-level constructions
in Taylor–Wiles patching: for a scalar tower `R → S → V` and a group representation
`ρ : Representation S G V`, the submodule `D : Submodule S V` models forms of a fixed local type,
subgroups `K ⊇ ker π` model level subgroups with residual quotient `Q ≅ K / ker π`,
`Λ : Submodule R V` models an integral lattice, and `A : Subalgebra R (Module.End S V)` models a
subalgebra of local Hecke operators.

For a subgroup `K ≤ G` and a surjective homomorphism `π : K →* Q`, the `ker π`-invariant subspace
`M = D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype)` carries a canonical quotient
representation `Representation.quotientToInvariantsInf` of `Q`, which restricts to
`Representation.quotientToInvariantsEndPreserving` valued in `Λ`-preserving endomorphisms when `K`
preserves the lattice `Λ`. Its `Q`-fixed vectors are precisely the `K`-invariant vectors
`D ⊓ invariants (ρ.comp K.subtype)`, and elements of `Q` lifting to `k ∈ K` with `ρ k ∈ A` lie in
`A.restrictEndPreserving M Λ` (defined in `TauCeti.LinearAlgebra.End.Preserving`).

Moreover, for the `K`-fixed carrier `N = D ⊓ invariants (ρ.comp K.subtype)`, if an operator
`a ∈ A.restrictEndPreserving N Λ` maps `N` into an auxiliary submodule `L : Submodule S V`, an
operator `H ∈ A` preserves `D`, `L`, and `Λ`, and every `k ∈ K` admits an element `x : G` fixing
`L` such that `ρ k * ρ x` commutes with `H`, then for every polynomial `P : R[X]` the composite
`Polynomial.aeval H P ∘ a` again belongs to `A.restrictEndPreserving N Λ` (the restriction algebra
on the `K`-fixed carrier `N`).

## Main definitions and results

* `Representation.quotientToInvariantsInf`, `Representation.quotientToInvariantsInf_apply_apply`,
  `Representation.quotientToInvariantsInf_apply_eq`,
  `Representation.quotientToInvariantsInf_unique`,
  `Representation.mem_inf_invariants_iff_forall_quotientToInvariantsInf_eq`,
  `Representation.map_subtype_invariants_quotientToInvariantsInf`: quotient representation of `Q` on
  `D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype)`, its uniqueness, and characterization of
  its `Q`-invariants as `D ⊓ invariants (ρ.comp K.subtype)`.
* `Representation.quotientToInvariantsEndPreserving`,
  `Representation.val_quotientToInvariantsEndPreserving`,
  `Representation.quotientToInvariantsEndPreserving_apply_apply`,
  `Representation.quotientToInvariantsEndPreserving_apply_eq`,
  `Representation.quotientToInvariantsEndPreserving_unique`: restriction of
  `quotientToInvariantsInf` to `Λ`-preserving endomorphisms and its uniqueness.
* `Representation.mem_inf_invariants_iff_forall_quotientToInvariantsEndPreserving_eq`:
  `Q`-invariants equal `D ⊓ invariants (ρ.comp K.subtype)`.
* `Representation.quotientToInvariantsEndPreserving_mem_restrictEndPreserving`: membership of lifted
  `Q`-actions in `A.restrictEndPreserving`.
* `Representation.aeval_mem_inf_invariants`: under compatibility hypotheses on `H` (preserving `D`
  and `L`) and `hcomm`, `Polynomial.aeval H P` preserves `D ⊓ invariants (ρ.comp K.subtype)` on
  vectors in `L`.
* `Representation.exists_mem_restrictEndPreserving_aeval`: under compatibility hypotheses on `H`
  (preserving `D`, `L`, `Λ`), `a` (mapping into `L`), and `hcomm`, composition with
  `Polynomial.aeval H P` stays in `A.restrictEndPreserving`.

## Provenance

Adapted and generalized from `New.Patching.BaseLevel.residueRep`,
`New.Patching.BaseLevel.mem_formsOfLevel_empty_iff_residueRep_fixed`,
`New.Patching.BaseLevel.residueRep_mem_localOperators`, and
`New.Patching.BaseLevel.exists_localOperators_aeval_hecke` in `src/Lib/GaloisRep/TaylorWiles.lean`
of `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial

namespace Representation

section QuotientInvariants

variable {R S G Q V : Type*} [CommSemiring R] [CommRing S] [Group G] [Group Q]
  [AddCommGroup V] [Module S V] [Module R V] [SMul R S] [SMulCommClass S R V]
  [IsScalarTower R S V]

/-- The `S`-linear equivalence identifying the `π.ker`-invariants of the subrepresentation of `K` on
`D` with `D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype)`. -/
private noncomputable def subrepresentationKerInvariantsEquiv (ρ : Representation S G V)
    {K : Subgroup G} (π : K →* Q) (D : Submodule S V) (hD : ∀ k : K, ∀ v ∈ D, ρ k v ∈ D) :
    invariants ((Representation.subrepresentation (ρ.comp K.subtype) D
        (fun k ↦ le_iff_mem_imp_mem.mpr fun v hv ↦ hD k v hv)).comp π.ker.subtype) ≃ₗ[S]
      ↥(D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype)) :=
  (LinearEquiv.ofEq _ _ (congrArg invariants
    (Representation.subrepresentation_comp (ρ.comp K.subtype)
      (fun k ↦ le_iff_mem_imp_mem.mpr fun v hv ↦ hD k v hv) π.ker.subtype))).trans
    ((Representation.subrepresentationInvariantsEquiv
      ((ρ.comp K.subtype).comp π.ker.subtype)
      (fun h ↦ le_iff_mem_imp_mem.mpr fun v hv ↦ hD (π.ker.subtype h) v hv)).trans
      (LinearEquiv.ofEq _ _ (by rw [invariants_comp_comp_subtype, inf_comm])))

private lemma coe_subrepresentationKerInvariantsEquiv_apply (ρ : Representation S G V)
    {K : Subgroup G} (π : K →* Q) (D : Submodule S V) (hD : ∀ k : K, ∀ v ∈ D, ρ k v ∈ D)
    (w : invariants ((Representation.subrepresentation (ρ.comp K.subtype) D
      (fun k ↦ le_iff_mem_imp_mem.mpr fun v hv ↦ hD k v hv)).comp π.ker.subtype)) :
    (subrepresentationKerInvariantsEquiv ρ π D hD w : V) = ((w : D) : V) := by
  simp only [subrepresentationKerInvariantsEquiv, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, coe_subrepresentationInvariantsEquiv_apply]

private lemma coe_subrepresentationKerInvariantsEquiv_symm_apply (ρ : Representation S G V)
    {K : Subgroup G} (π : K →* Q) (D : Submodule S V) (hD : ∀ k : K, ∀ v ∈ D, ρ k v ∈ D)
    (z : ↥(D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype))) :
    (((subrepresentationKerInvariantsEquiv ρ π D hD).symm z : D) : V) = z := by
  simp only [subrepresentationKerInvariantsEquiv, LinearEquiv.symm_trans_apply,
    LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply,
    coe_coe_subrepresentationInvariantsEquiv_symm_apply]

private lemma conjAlgEquiv_toMulEquiv_apply {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [Module S M₁] [Module S M₂] (e : M₁ ≃ₗ[S] M₂) (f : Module.End S M₁) (y : M₂) :
    (e.conjAlgEquiv S).toMulEquiv f y = e (f (e.symm y)) :=
  rfl

/-- The quotient representation of `Q` on
`D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype)` induced by a surjective homomorphism
`π : K →* Q`. -/
noncomputable def quotientToInvariantsInf (ρ : Representation S G V) {K : Subgroup G}
    (π : K →* Q) (hπ : Function.Surjective π)
    (D : Submodule S V) (hD : ∀ k : K, ∀ v ∈ D, ρ k v ∈ D) :
    Representation S Q ↥(D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype)) :=
  ((subrepresentationKerInvariantsEquiv ρ π D hD).conjAlgEquiv S).toMonoidHom.comp
    (((Representation.subrepresentation (ρ.comp K.subtype) D
        (fun k ↦ le_iff_mem_imp_mem.mpr fun v hv ↦ hD k v hv)).quotientToInvariants π.ker).comp
      (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm.toMonoidHom)

/-- Evaluating `quotientToInvariantsInf` at a lifted element `π k` acts as `ρ k`. -/
@[simp]
theorem quotientToInvariantsInf_apply_apply (ρ : Representation S G V) {K : Subgroup G}
    (π : K →* Q) (hπ : Function.Surjective π)
    (D : Submodule S V) (hD : ∀ k : K, ∀ v ∈ D, ρ k v ∈ D)
    (k : K) (y : ↥(D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype))) :
    (ρ.quotientToInvariantsInf π hπ D hD (π k) y : V) = ρ k y := by
  have hq : (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm (π k) = (k : K ⧸ π.ker) :=
    (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm_apply_eq.mpr rfl
  simp only [quotientToInvariantsInf, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hq,
    conjAlgEquiv_toMulEquiv_apply, coe_subrepresentationKerInvariantsEquiv_apply,
    coe_quotientToInvariants_mk_apply]
  exact congrArg (ρ k) (coe_subrepresentationKerInvariantsEquiv_symm_apply ρ π D hD y)

/-- Any lift `k : K` of `q : Q` computes `quotientToInvariantsInf ... q` on `M`. -/
theorem quotientToInvariantsInf_apply_eq (ρ : Representation S G V) {K : Subgroup G}
    (π : K →* Q) (hπ : Function.Surjective π)
    (D : Submodule S V) (hD : ∀ k : K, ∀ v ∈ D, ρ k v ∈ D)
    {q : Q} {k : K} (hk : π k = q)
    (y : ↥(D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype))) :
    (ρ.quotientToInvariantsInf π hπ D hD q y : V) = ρ k y := by
  subst hk
  exact ρ.quotientToInvariantsInf_apply_apply π hπ D hD k y

/-- `quotientToInvariantsInf` is the unique representation of `Q` on
`D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype)` acting as `ρ k` at every `π k`. -/
theorem quotientToInvariantsInf_unique (ρ : Representation S G V) {K : Subgroup G}
    (π : K →* Q) (hπ : Function.Surjective π)
    (D : Submodule S V) (hD : ∀ k : K, ∀ v ∈ D, ρ k v ∈ D)
    {σ : Representation S Q ↥(D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype))}
    (hσ : ∀ (k : K) (y : ↥(D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype))),
      (σ (π k) y : V) = ρ k y) :
    σ = ρ.quotientToInvariantsInf π hπ D hD :=
  MonoidHom.ext fun q ↦ LinearMap.ext fun y ↦ Subtype.ext <| by
    obtain ⟨k, rfl⟩ := hπ q
    rw [hσ k y, ρ.quotientToInvariantsInf_apply_apply]

/-- A vector in `D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype)` is fixed by `K` if and
only if it is fixed by the quotient representation `quotientToInvariantsInf` of `Q`. -/
theorem mem_inf_invariants_iff_forall_quotientToInvariantsInf_eq
    (ρ : Representation S G V) {K : Subgroup G} (π : K →* Q) (hπ : Function.Surjective π)
    (D : Submodule S V) (hD : ∀ k : K, ∀ v ∈ D, ρ k v ∈ D)
    (y : ↥(D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype))) :
    (y : V) ∈ D ⊓ invariants (ρ.comp K.subtype) ↔
      ∀ q : Q, ρ.quotientToInvariantsInf π hπ D hD q y = y := by
  constructor
  · intro hy q
    obtain ⟨k, rfl⟩ := hπ q
    apply Subtype.ext
    rw [ρ.quotientToInvariantsInf_apply_apply]
    exact hy.right k
  · intro hy
    refine ⟨y.property.left, fun k ↦ ?_⟩
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
    rw [← ρ.quotientToInvariantsInf_apply_apply π hπ D hD k y, hy (π k)]

/-- The `Q`-invariants of `quotientToInvariantsInf`, viewed as a submodule of `V`, are
`D ⊓ invariants (ρ.comp K.subtype)`. -/
theorem map_subtype_invariants_quotientToInvariantsInf
    (ρ : Representation S G V) {K : Subgroup G} (π : K →* Q) (hπ : Function.Surjective π)
    (D : Submodule S V) (hD : ∀ k : K, ∀ v ∈ D, ρ k v ∈ D) :
    (ρ.quotientToInvariantsInf π hπ D hD).invariants.map
        (D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype)).subtype =
      D ⊓ invariants (ρ.comp K.subtype) := by
  ext v
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (ρ.mem_inf_invariants_iff_forall_quotientToInvariantsInf_eq π hπ D hD y).mpr hy
  · intro hv
    refine ⟨⟨v, hv.left, fun h ↦ ?_⟩, ?_, rfl⟩
    · obtain ⟨k, _, hEq⟩ := h.property
      simpa [← hEq] using hv.right k
    · exact (ρ.mem_inf_invariants_iff_forall_quotientToInvariantsInf_eq π hπ D hD _).mp hv

/-- The quotient action of `Q` on `M = D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype)`
induced by a surjective homomorphism `π : K →* Q`, valued in `Λ`-preserving endomorphisms of `M`. -/
noncomputable def quotientToInvariantsEndPreserving (ρ : Representation S G V) {K : Subgroup G}
    (π : K →* Q) (hπ : Function.Surjective π)
    (D : Submodule S V) (hD : ∀ k : K, ∀ v ∈ D, ρ k v ∈ D)
    (Λ : Submodule R V) (hΛ : ∀ k : K, ∀ v ∈ Λ, ρ k v ∈ Λ) :
    Q →* ((Λ.comap
      ((D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype)).subtype.restrictScalars
        R)).endPreserving S) :=
  (ρ.quotientToInvariantsInf π hπ D hD).codRestrict
    ((Λ.comap
      ((D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype)).subtype.restrictScalars
        R)).endPreserving S)
    fun q ↦ by
      obtain ⟨k, rfl⟩ := hπ q
      refine (Submodule.mem_endPreserving S).mpr fun y hy ↦ ?_
      rw [Submodule.mem_comap, LinearMap.coe_restrictScalars, Submodule.coe_subtype] at hy ⊢
      rw [ρ.quotientToInvariantsInf_apply_apply]
      exact hΛ k y hy

/-- The underlying endomorphism of `quotientToInvariantsEndPreserving` is
`quotientToInvariantsInf`. -/
@[simp]
theorem val_quotientToInvariantsEndPreserving (ρ : Representation S G V) {K : Subgroup G}
    (π : K →* Q) (hπ : Function.Surjective π)
    (D : Submodule S V) (hD : ∀ k : K, ∀ v ∈ D, ρ k v ∈ D)
    (Λ : Submodule R V) (hΛ : ∀ k : K, ∀ v ∈ Λ, ρ k v ∈ Λ) (q : Q) :
    (ρ.quotientToInvariantsEndPreserving π hπ D hD Λ hΛ q).val =
      ρ.quotientToInvariantsInf π hπ D hD q :=
  (rfl)

/-- Evaluating `quotientToInvariantsEndPreserving` at a lifted element `π k` acts as `ρ k`. -/
theorem quotientToInvariantsEndPreserving_apply_apply (ρ : Representation S G V) {K : Subgroup G}
    (π : K →* Q) (hπ : Function.Surjective π)
    (D : Submodule S V) (hD : ∀ k : K, ∀ v ∈ D, ρ k v ∈ D)
    (Λ : Submodule R V) (hΛ : ∀ k : K, ∀ v ∈ Λ, ρ k v ∈ Λ)
    (k : K) (y : ↥(D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype))) :
    ((ρ.quotientToInvariantsEndPreserving π hπ D hD Λ hΛ (π k)).val y : V) = ρ k y := by
  simp

/-- Any lift `k : K` of `q : Q` computes `quotientToInvariantsEndPreserving ... q` on `M`. -/
theorem quotientToInvariantsEndPreserving_apply_eq (ρ : Representation S G V) {K : Subgroup G}
    (π : K →* Q) (hπ : Function.Surjective π)
    (D : Submodule S V) (hD : ∀ k : K, ∀ v ∈ D, ρ k v ∈ D)
    (Λ : Submodule R V) (hΛ : ∀ k : K, ∀ v ∈ Λ, ρ k v ∈ Λ)
    {q : Q} {k : K} (hk : π k = q)
    (y : ↥(D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype))) :
    ((ρ.quotientToInvariantsEndPreserving π hπ D hD Λ hΛ q).val y : V) = ρ k y := by
  subst hk
  simp

/-- `quotientToInvariantsEndPreserving` is the unique homomorphism from `Q` into `Λ`-preserving
endomorphisms of `D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype)` acting as `ρ k` at every
`π k`. -/
theorem quotientToInvariantsEndPreserving_unique (ρ : Representation S G V) {K : Subgroup G}
    (π : K →* Q) (hπ : Function.Surjective π)
    (D : Submodule S V) (hD : ∀ k : K, ∀ v ∈ D, ρ k v ∈ D)
    (Λ : Submodule R V) (hΛ : ∀ k : K, ∀ v ∈ Λ, ρ k v ∈ Λ)
    {σ : Q →* ((Λ.comap
      ((D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype)).subtype.restrictScalars
        R)).endPreserving S)}
    (hσ : ∀ (k : K) (y : ↥(D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype))),
      ((σ (π k)).val y : V) = ρ k y) :
    σ = ρ.quotientToInvariantsEndPreserving π hπ D hD Λ hΛ :=
  MonoidHom.ext fun q ↦ Subtype.ext <| LinearMap.ext fun y ↦ Subtype.ext <| by
    obtain ⟨k, rfl⟩ := hπ q
    rw [hσ k y, ρ.quotientToInvariantsEndPreserving_apply_apply]

/-- A vector in `D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype)` is fixed by `K` if and only
if it is fixed by the quotient action `quotientToInvariantsEndPreserving` of `Q`. -/
theorem mem_inf_invariants_iff_forall_quotientToInvariantsEndPreserving_eq
    (ρ : Representation S G V) {K : Subgroup G} (π : K →* Q) (hπ : Function.Surjective π)
    (D : Submodule S V) (hD : ∀ k : K, ∀ v ∈ D, ρ k v ∈ D)
    (Λ : Submodule R V) (hΛ : ∀ k : K, ∀ v ∈ Λ, ρ k v ∈ Λ)
    (y : ↥(D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype))) :
    (y : V) ∈ D ⊓ invariants (ρ.comp K.subtype) ↔
      ∀ q : Q, (ρ.quotientToInvariantsEndPreserving π hπ D hD Λ hΛ q).val y = y := by
  simpa only [val_quotientToInvariantsEndPreserving] using
    ρ.mem_inf_invariants_iff_forall_quotientToInvariantsInf_eq π hπ D hD y

/-- If `q : Q` lifts to `k : K` whose action `ρ k` lies in `A`, then
`quotientToInvariantsEndPreserving ... q` belongs to `A.restrictEndPreserving`. -/
theorem quotientToInvariantsEndPreserving_mem_restrictEndPreserving (ρ : Representation S G V)
    {K : Subgroup G} (π : K →* Q) (hπ : Function.Surjective π)
    (D : Submodule S V) (hD : ∀ k : K, ∀ v ∈ D, ρ k v ∈ D)
    (Λ : Submodule R V) (hΛ : ∀ k : K, ∀ v ∈ Λ, ρ k v ∈ Λ)
    (A : Subalgebra R (Module.End S V)) {q : Q} {k : K} (hk : π k = q) (hkA : ρ k ∈ A) :
    ρ.quotientToInvariantsEndPreserving π hπ D hD Λ hΛ q ∈
      A.restrictEndPreserving (D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype)) Λ :=
  Subalgebra.mem_restrictEndPreserving.mpr
    ⟨ρ k, hkA, fun y ↦ ρ.quotientToInvariantsEndPreserving_apply_eq π hπ D hD Λ hΛ hk y⟩

end QuotientInvariants

section PolynomialStability

variable {R S G V : Type*} [CommSemiring R] [CommRing S] [Group G]
  [AddCommGroup V] [Module S V] [Module R V] [SMul R S] [SMulCommClass S R V]
  [IsScalarTower R S V]

/-- If `H : Module.End S V` preserves `D` and `L`, and every `k : K` admits `x : G` fixing `L`
such that `ρ k * ρ x` commutes with `H`, then `Polynomial.aeval H P` maps any vector
`z ∈ D ⊓ invariants (ρ.comp K.subtype)` lying in `L` into `D ⊓ invariants (ρ.comp K.subtype)`. -/
theorem aeval_mem_inf_invariants (ρ : Representation S G V) {K : Subgroup G}
    {D L : Submodule S V} {H : Module.End S V}
    (hHD : ∀ z ∈ D, H z ∈ D) (hHL : ∀ z ∈ L, H z ∈ L)
    (hcomm : ∀ k : K, ∃ x : G, (∀ z ∈ L, ρ x z = z) ∧ Commute (ρ k * ρ x) H)
    (P : R[X]) {z : V} (hz : z ∈ D ⊓ invariants (ρ.comp K.subtype)) (hzL : z ∈ L) :
    Polynomial.aeval H P z ∈ D ⊓ invariants (ρ.comp K.subtype) := by
  have hTD : Polynomial.aeval H P ∈ (D.restrictScalars R).endPreserving S :=
    Submodule.aeval_mem_endPreserving S
      ((Submodule.mem_endPreserving (p := D.restrictScalars R) S).mpr hHD) P
  have hTL : Polynomial.aeval H P ∈ (L.restrictScalars R).endPreserving S :=
    Submodule.aeval_mem_endPreserving S
      ((Submodule.mem_endPreserving (p := L.restrictScalars R) S).mpr hHL) P
  refine ⟨((Submodule.mem_endPreserving S).mp hTD) z hz.left, fun k ↦ ?_⟩
  obtain ⟨x, hxL, hxcomm⟩ := hcomm k
  have hxcommP : Commute (ρ k * ρ x) (Polynomial.aeval H P) :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton R H) hxcomm
  calc ρ k (Polynomial.aeval H P z)
      = ρ k (ρ x (Polynomial.aeval H P z)) := by
        rw [hxL _ (((Submodule.mem_endPreserving S).mp hTL) z hzL)]
    _ = (ρ k * ρ x) (Polynomial.aeval H P z) := (mul_apply_eq_comp _ _ _).symm
    _ = Polynomial.aeval H P ((ρ k * ρ x) z) := LinearMap.congr_fun hxcommP.eq z
    _ = Polynomial.aeval H P (ρ k (ρ x z)) := by rw [mul_apply_eq_comp]
    _ = Polynomial.aeval H P z := by
      rw [hxL z hzL]
      exact congrArg (Polynomial.aeval H P) (hz.right k)

/-- For the `K`-fixed carrier `N = D ⊓ invariants (ρ.comp K.subtype)`, if
`a ∈ A.restrictEndPreserving N Λ` maps `N` into an auxiliary submodule `L`, an operator `H ∈ A`
preserves `D`, `L`, and `Λ`, and every `k ∈ K` admits `x : G` fixing `L` such that `ρ k * ρ x`
commutes with `H`, then for every polynomial `P : R[X]` there is `b ∈ A.restrictEndPreserving N Λ`
satisfying `(b y : V) = Polynomial.aeval H P (a y : V)`. -/
theorem exists_mem_restrictEndPreserving_aeval (ρ : Representation S G V) {K : Subgroup G}
    (D L : Submodule S V) (Λ : Submodule R V) (A : Subalgebra R (Module.End S V))
    {a : (Λ.comap
      ((D ⊓ invariants (ρ.comp K.subtype)).subtype.restrictScalars R)).endPreserving S}
    (ha : a ∈ A.restrictEndPreserving (D ⊓ invariants (ρ.comp K.subtype)) Λ)
    (haL : ∀ y : ↥(D ⊓ invariants (ρ.comp K.subtype)), (a.val y : V) ∈ L)
    {H : Module.End S V} (hHA : H ∈ A)
    (hHΛ : H ∈ Λ.endPreserving S) (hHD : ∀ z ∈ D, H z ∈ D) (hHL : ∀ z ∈ L, H z ∈ L)
    (hcomm : ∀ k : K, ∃ x : G, (∀ z ∈ L, ρ x z = z) ∧ Commute (ρ k * ρ x) H) (P : R[X]) :
    ∃ b ∈ A.restrictEndPreserving (D ⊓ invariants (ρ.comp K.subtype)) Λ,
      ∀ y : ↥(D ⊓ invariants (ρ.comp K.subtype)),
        (b.val y : V) = Polynomial.aeval H P (a.val y : V) := by
  have hTA : Polynomial.aeval H P ∈ A :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hHA) (aeval_mem_adjoin_singleton R H)
  have hTΛ : Polynomial.aeval H P ∈ Λ.endPreserving S :=
    Submodule.aeval_mem_endPreserving S hHΛ P
  obtain ⟨a', ha'A, ha'eq⟩ := Subalgebra.mem_restrictEndPreserving.mp ha
  let bMap : Module.End S ↥(D ⊓ invariants (ρ.comp K.subtype)) :=
    (Polynomial.aeval H P ∘ₗ
      (D ⊓ invariants (ρ.comp K.subtype)).subtype ∘ₗ a.val).codRestrict
      (D ⊓ invariants (ρ.comp K.subtype)) fun y ↦ by
        simpa only [LinearMap.comp_apply, Submodule.coe_subtype] using
          ρ.aeval_mem_inf_invariants hHD hHL hcomm P (a.val y).property (haL y)
  refine ⟨⟨bMap,
      (Submodule.mem_endPreserving S).mpr fun y hy ↦ by
        have hay := (Submodule.mem_endPreserving S).mp a.property y hy
        rw [Submodule.mem_comap, LinearMap.coe_restrictScalars, Submodule.coe_subtype] at hay ⊢
        simp only [bMap, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.coe_subtype]
        exact (Submodule.mem_endPreserving S).mp hTΛ _ hay⟩,
    Subalgebra.mem_restrictEndPreserving.mpr ⟨Polynomial.aeval H P * a', A.mul_mem hTA ha'A,
      fun y ↦ congrArg (Polynomial.aeval H P) (ha'eq y)⟩,
    fun _ ↦ rfl⟩

end PolynomialStability

end Representation
