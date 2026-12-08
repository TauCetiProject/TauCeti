/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.LinearAlgebra.End.Preserving

/-!
# Quotient level actions and local operator subalgebras on invariant spaces

Let `R → S → V` be a scalar tower, `ρ : Representation S G V` a group representation,
`D : Submodule S V` a base-type submodule, `Λ : Submodule R V` an integral lattice, and
`A : Subalgebra R (Module.End S V)` a subalgebra of local operators.

For a subgroup `K ≤ G` and a surjective homomorphism `π : K →* Q`, the principal-level space
`M = D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype)` carries a canonical action
`Representation.quotientLevelRep` of `Q` preserving the lattice `Λ`. Its `Q`-fixed vectors are
precisely the `K`-invariant vectors `D ⊓ invariants (ρ.comp K.subtype)`, and elements of `Q` that
lift to `k ∈ K` with `ρ k ∈ A` lie in the restricted local-operator subalgebra
`Subalgebra.localEndSubalgebra A M Λ`.

Moreover, if an operator `a ∈ A.localEndSubalgebra M Λ` maps `M` into an auxiliary submodule
`L : Submodule S V` preserved by `H ∈ A`, and every `k` in the level subgroup admits an element
`x : G` fixing `L` such that `ρ k * ρ x` commutes with `A`, then for every polynomial `P : R[X]`
the composite `Polynomial.aeval H P ∘ a` again belongs to `A.localEndSubalgebra M Λ`.

## Main definitions and results

* `Subalgebra.localEndSubalgebra`: `R`-subalgebra of `Λ`-preserving endomorphisms of `M` agreeing
  on `M` with an element of `A`.
* `Representation.quotientLevelRep`, `Representation.quotientLevelRep_apply_eq`: quotient action of
  `Q` on `D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype)` preserving `Λ`.
* `Representation.mem_inf_invariants_iff_forall_quotientLevelRep_eq`: `Q`-invariants equal
  `D ⊓ invariants (ρ.comp K.subtype)`.
* `Representation.quotientLevelRep_mem_localEndSubalgebra`: membership of lifted `Q`-actions in
  `A.localEndSubalgebra`.
* `Representation.exists_mem_localEndSubalgebra_aeval`: composition with `Polynomial.aeval H P`
  stays in `A.localEndSubalgebra`.

## Provenance

Adapted and generalized from `New.Patching.BaseLevel.localOperators`,
`New.Patching.BaseLevel.residueRep`,
`New.Patching.BaseLevel.mem_formsOfLevel_empty_iff_residueRep_fixed`,
`New.Patching.BaseLevel.residueRep_mem_localOperators`, and
`New.Patching.BaseLevel.exists_localOperators_aeval_hecke` in `src/Lib/GaloisRep/TaylorWiles.lean`
of `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial

namespace Subalgebra

variable {R S V : Type*} [CommSemiring R] [Semiring S] [AddCommMonoid V]
  [Module S V] [Module R V] [SMul R S] [SMulCommClass S R V] [IsScalarTower R S V]

/-- The `R`-subalgebra of `Λ`-preserving `S`-linear endomorphisms of `M` that agree on `M` with
some operator in `A`. -/
def localEndSubalgebra (A : Subalgebra R (Module.End S V)) (M : Submodule S V)
    (Λ : Submodule R V) :
    Subalgebra R ((Λ.comap (M.subtype.restrictScalars R)).endPreserving S) where
  carrier := {a | ∃ b ∈ A, ∀ y : M, (a.val y : V) = b y}
  mul_mem' := by
    rintro a₁ a₂ ⟨b₁, hb₁, h₁⟩ ⟨b₂, hb₂, h₂⟩
    exact ⟨b₁ * b₂, A.mul_mem hb₁ hb₂, fun y ↦ by
      simp [h₁, h₂]⟩
  add_mem' := by
    rintro a₁ a₂ ⟨b₁, hb₁, h₁⟩ ⟨b₂, hb₂, h₂⟩
    exact ⟨b₁ + b₂, A.add_mem hb₁ hb₂, fun y ↦ by
      simp [LinearMap.add_apply, h₁, h₂]⟩
  algebraMap_mem' r :=
    ⟨algebraMap R (Module.End S V) r, A.algebraMap_mem r, fun y ↦ by
      simp [Module.algebraMap_end_apply]⟩

@[simp]
theorem mem_localEndSubalgebra {A : Subalgebra R (Module.End S V)} {M : Submodule S V}
    {Λ : Submodule R V}
    {a : (Λ.comap (M.subtype.restrictScalars R)).endPreserving S} :
    a ∈ A.localEndSubalgebra M Λ ↔ ∃ b ∈ A, ∀ y : M, (a.val y : V) = b y :=
  Iff.rfl

end Subalgebra

namespace Representation

section QuotientLevel

variable {R S G Q V : Type*} [CommSemiring R] [CommRing S] [Group G] [Group Q]
  [AddCommGroup V] [Module S V] [Module R V] [SMul R S] [SMulCommClass S R V]
  [IsScalarTower R S V]

/-- The quotient action of `Q` on `M = D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype)`
induced by a surjective homomorphism `π : K →* Q`, valued in `Λ`-preserving endomorphisms of `M`. -/
noncomputable def quotientLevelRep (ρ : Representation S G V) {K : Subgroup G}
    (π : K →* Q) (hπ : Function.Surjective π)
    (D : Submodule S V) (hD : ∀ k : K, ∀ v ∈ D, ρ k v ∈ D)
    (Λ : Submodule R V) (hΛ : ∀ k : K, ∀ v ∈ Λ, ρ k v ∈ Λ) :
    Q →* ((Λ.comap
      ((D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype)).subtype.restrictScalars
        R)).endPreserving S) where
  toFun q :=
    let k : K := (hπ q).choose
    ⟨(ρ k).restrict fun y hy ↦ ⟨hD k y hy.left, fun ⟨g, hg⟩ ↦ by
      obtain ⟨k', hk', rfl⟩ := Subgroup.mem_map.mp hg
      have hconj : k⁻¹ * k' * k ∈ π.ker := by
        simp [MonoidHom.mem_ker, MonoidHom.mem_ker.mp hk']
      have hfix := hy.right ⟨k⁻¹ * k' * k, Subgroup.mem_map_of_mem K.subtype hconj⟩
      have hmul : (k' : G) * (k : G) = (k : G) * ((k⁻¹ * k' * k : K) : G) := by
        simp [mul_assoc]
      calc ρ k' (ρ k y) = ρ ((k' : G) * (k : G)) y := by rw [map_mul, mul_apply_eq_comp]
        _ = ρ ((k : G) * ((k⁻¹ * k' * k : K) : G)) y := by rw [hmul]
        _ = ρ k (ρ ((k⁻¹ * k' * k : K) : G) y) := by rw [map_mul, mul_apply_eq_comp]
        _ = ρ k y := by simpa using congrArg (ρ k) hfix⟩,
      (Submodule.mem_endPreserving S).mpr fun y hy ↦ hΛ k y hy⟩
  map_one' := by
    apply Subtype.ext; ext y : 2
    have hker : (hπ 1).choose ∈ π.ker := (hπ 1).choose_spec
    exact y.property.right ⟨((hπ 1).choose : G), Subgroup.mem_map_of_mem K.subtype hker⟩
  map_mul' q₁ q₂ := by
    apply Subtype.ext; ext y : 2
    set k₁ := (hπ q₁).choose
    set k₂ := (hπ q₂).choose
    set k₁₂ := (hπ (q₁ * q₂)).choose
    have hk₁ : π k₁ = q₁ := (hπ q₁).choose_spec
    have hk₂ : π k₂ = q₂ := (hπ q₂).choose_spec
    have hk₁₂ : π k₁₂ = q₁ * q₂ := (hπ (q₁ * q₂)).choose_spec
    have hker : (k₁ * k₂)⁻¹ * k₁₂ ∈ π.ker := by
      simp [MonoidHom.mem_ker, hk₁, hk₂, hk₁₂]
    have hfix := y.property.right ⟨((k₁ * k₂)⁻¹ * k₁₂ : K), Subgroup.mem_map_of_mem K.subtype hker⟩
    have hmul : (k₁₂ : G) = (k₁ : G) * (k₂ : G) * (((k₁ * k₂)⁻¹ * k₁₂ : K) : G) := by
      simp [mul_assoc]
    calc ρ k₁₂ y = ρ ((k₁ : G) * (k₂ : G) * (((k₁ * k₂)⁻¹ * k₁₂ : K) : G)) y := by rw [hmul]
      _ = ρ k₁ (ρ k₂ (ρ (((k₁ * k₂)⁻¹ * k₁₂ : K) : G) y)) := by
        simp [map_mul, mul_apply_eq_comp]
      _ = ρ k₁ (ρ k₂ y) := by simpa using congrArg (fun z ↦ ρ k₁ (ρ k₂ z)) hfix

/-- Any lift `k : K` of `q : Q` computes `quotientLevelRep ... q` on `M`. -/
theorem quotientLevelRep_apply_eq (ρ : Representation S G V) {K : Subgroup G}
    (π : K →* Q) (hπ : Function.Surjective π)
    (D : Submodule S V) (hD : ∀ k : K, ∀ v ∈ D, ρ k v ∈ D)
    (Λ : Submodule R V) (hΛ : ∀ k : K, ∀ v ∈ Λ, ρ k v ∈ Λ)
    {q : Q} {k : K} (hk : π k = q)
    (y : ↥(D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype))) :
    ((ρ.quotientLevelRep π hπ D hD Λ hΛ q).val y : V) = ρ k y := by
  set k₀ := (hπ q).choose
  have hk₀ : π k₀ = q := (hπ q).choose_spec
  have hker : k⁻¹ * k₀ ∈ π.ker := by simp [MonoidHom.mem_ker, hk, hk₀]
  have hfix := y.property.right ⟨((k⁻¹ * k₀ : K) : G), Subgroup.mem_map_of_mem K.subtype hker⟩
  have hmul : (k₀ : G) = (k : G) * ((k⁻¹ * k₀ : K) : G) := by simp
  calc ((ρ.quotientLevelRep π hπ D hD Λ hΛ q).val y : V) = ρ k₀ y := rfl
    _ = ρ k (ρ ((k⁻¹ * k₀ : K) : G) y) := by rw [hmul, map_mul, mul_apply_eq_comp]
    _ = ρ k y := by simpa using congrArg (ρ k) hfix

/-- A vector in `D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype)` is fixed by `K` if and only
if it is fixed by the quotient action `quotientLevelRep` of `Q`. -/
theorem mem_inf_invariants_iff_forall_quotientLevelRep_eq (ρ : Representation S G V)
    {K : Subgroup G} (π : K →* Q) (hπ : Function.Surjective π)
    (D : Submodule S V) (hD : ∀ k : K, ∀ v ∈ D, ρ k v ∈ D)
    (Λ : Submodule R V) (hΛ : ∀ k : K, ∀ v ∈ Λ, ρ k v ∈ Λ)
    (y : ↥(D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype))) :
    (y : V) ∈ D ⊓ invariants (ρ.comp K.subtype) ↔
      ∀ q : Q, (ρ.quotientLevelRep π hπ D hD Λ hΛ q).val y = y := by
  constructor
  · intro hy q
    obtain ⟨k, hk⟩ := hπ q
    apply Subtype.ext
    rw [ρ.quotientLevelRep_apply_eq π hπ D hD Λ hΛ hk y]
    exact hy.right k
  · intro hy
    refine ⟨y.property.left, fun k ↦ ?_⟩
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
    rw [← ρ.quotientLevelRep_apply_eq π hπ D hD Λ hΛ (q := π k) rfl y, hy (π k)]

/-- If `q : Q` lifts to `k : K` whose action `ρ k` lies in `A`, then `quotientLevelRep ... q`
belongs to `A.localEndSubalgebra`. -/
theorem quotientLevelRep_mem_localEndSubalgebra (ρ : Representation S G V) {K : Subgroup G}
    (π : K →* Q) (hπ : Function.Surjective π)
    (D : Submodule S V) (hD : ∀ k : K, ∀ v ∈ D, ρ k v ∈ D)
    (Λ : Submodule R V) (hΛ : ∀ k : K, ∀ v ∈ Λ, ρ k v ∈ Λ)
    (A : Subalgebra R (Module.End S V)) {q : Q} {k : K} (hk : π k = q) (hkA : ρ k ∈ A) :
    ρ.quotientLevelRep π hπ D hD Λ hΛ q ∈
      A.localEndSubalgebra (D ⊓ invariants (ρ.comp (π.ker.map K.subtype).subtype)) Λ :=
  ⟨ρ k, hkA, fun y ↦ ρ.quotientLevelRep_apply_eq π hπ D hD Λ hΛ hk y⟩

end QuotientLevel

section LocalAeval

variable {R S G V : Type*} [CommSemiring R] [CommRing S] [Group G]
  [AddCommGroup V] [Module S V] [Module R V] [SMul R S] [SMulCommClass S R V]
  [IsScalarTower R S V]

/-- If `a ∈ A.localEndSubalgebra M Λ` maps `M = D ⊓ invariants (ρ.comp K.subtype)` into an
auxiliary submodule `L` preserved by `H ∈ A`, `A` preserves both `D` and `Λ`, and every `k ∈ K`
admits `x : G` fixing `L` such that `ρ k * ρ x` commutes with `A`, then for every polynomial
`P : R[X]` there is `b ∈ A.localEndSubalgebra M Λ` satisfying `(b y : V) = aeval H P (a y : V)`. -/
theorem exists_mem_localEndSubalgebra_aeval (ρ : Representation S G V) {K : Subgroup G}
    (D L : Submodule S V) (Λ : Submodule R V) (A : Subalgebra R (Module.End S V))
    (hA_Λ : A ≤ Λ.endPreserving S) (hA_D : ∀ T ∈ A, ∀ z ∈ D, T z ∈ D)
    (hcomm : ∀ k : K, ∃ x : G, (∀ z ∈ L, ρ x z = z) ∧ ∀ T ∈ A, Commute (ρ k * ρ x) T)
    {a : (Λ.comap
      ((D ⊓ invariants (ρ.comp K.subtype)).subtype.restrictScalars R)).endPreserving S}
    (ha : a ∈ A.localEndSubalgebra (D ⊓ invariants (ρ.comp K.subtype)) Λ)
    (haL : ∀ y : ↥(D ⊓ invariants (ρ.comp K.subtype)), (a.val y : V) ∈ L)
    {H : Module.End S V} (hHA : H ∈ A) (hHL : ∀ z ∈ L, H z ∈ L) (P : R[X]) :
    ∃ b ∈ A.localEndSubalgebra (D ⊓ invariants (ρ.comp K.subtype)) Λ,
      ∀ y : ↥(D ⊓ invariants (ρ.comp K.subtype)),
        (b.val y : V) = Polynomial.aeval H P (a.val y : V) := by
  have hTA : Polynomial.aeval H P ∈ A := by
    refine Polynomial.induction_on' P (fun p q hp hq ↦ by simpa using A.add_mem hp hq)
      (fun n r ↦ ?_)
    simpa [Polynomial.aeval_monomial, Algebra.smul_def] using
      A.mul_mem (A.algebraMap_mem r) (A.pow_mem hHA n)
  have hTL : Polynomial.aeval H P ∈ (L.restrictScalars R).endPreserving S := by
    have hH_mem : H ∈ (L.restrictScalars R).endPreserving S :=
      (Submodule.mem_endPreserving S).mpr hHL
    refine Polynomial.induction_on' P
      (fun p q hp hq ↦ by simpa using ((L.restrictScalars R).endPreserving S).add_mem hp hq)
      (fun n r ↦ ?_)
    simpa [Polynomial.aeval_monomial, Algebra.smul_def] using
      ((L.restrictScalars R).endPreserving S).mul_mem
        (((L.restrictScalars R).endPreserving S).algebraMap_mem r)
        (((L.restrictScalars R).endPreserving S).pow_mem hH_mem n)
  have hM : ∀ y : ↥(D ⊓ invariants (ρ.comp K.subtype)),
      Polynomial.aeval H P (a.val y : V) ∈ D ⊓ invariants (ρ.comp K.subtype) := fun y ↦ by
    refine ⟨hA_D _ hTA _ (a.val y).property.left, fun k ↦ ?_⟩
    obtain ⟨x, hxL, hxcomm⟩ := hcomm k
    have h1 : ρ x (Polynomial.aeval H P (a.val y : V)) = Polynomial.aeval H P (a.val y : V) :=
      hxL _ (((Submodule.mem_endPreserving S).mp hTL) _ (haL y))
    have h2 : ρ x (a.val y : V) = a.val y := hxL _ (haL y)
    have h3 : ρ k (a.val y : V) = a.val y := (a.val y).property.right k
    calc ρ k (Polynomial.aeval H P (a.val y : V))
        = ρ k (ρ x (Polynomial.aeval H P (a.val y : V))) := by rw [h1]
      _ = (ρ k * ρ x) (Polynomial.aeval H P (a.val y : V)) := rfl
      _ = Polynomial.aeval H P ((ρ k * ρ x) (a.val y : V)) :=
          LinearMap.congr_fun (hxcomm _ hTA).eq _
      _ = Polynomial.aeval H P (ρ k (ρ x (a.val y : V))) := rfl
      _ = Polynomial.aeval H P (a.val y : V) := by rw [h2, h3]
  obtain ⟨a', ha'A, ha'eq⟩ := ha
  let b : (Λ.comap
      ((D ⊓ invariants (ρ.comp K.subtype)).subtype.restrictScalars R)).endPreserving S :=
    ⟨(Polynomial.aeval H P ∘ₗ (D ⊓ invariants (ρ.comp K.subtype)).subtype ∘ₗ a.val).codRestrict
        (D ⊓ invariants (ρ.comp K.subtype)) hM,
      (Submodule.mem_endPreserving S).mpr fun y hy ↦
        ((Submodule.mem_endPreserving S).mp (hA_Λ hTA)) _
          (((Submodule.mem_endPreserving S).mp a.property) y hy)⟩
  exact ⟨b, ⟨Polynomial.aeval H P * a', A.mul_mem hTA ha'A,
      fun y ↦ congrArg (Polynomial.aeval H P) (ha'eq y)⟩,
    fun _ ↦ rfl⟩

end LocalAeval

end Representation
