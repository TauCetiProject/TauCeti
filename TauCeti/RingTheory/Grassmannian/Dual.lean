/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.LinearAlgebra.PerfectPairing.BaseChange
public import TauCeti.RingTheory.Grassmannian.Basic

import TauCeti.LinearAlgebra.Dual.CancelBaseChange
import TauCeti.LinearAlgebra.Dual.Rank
import TauCeti.RingTheory.Grassmannian.Isotropic
import TauCeti.Algebra.Module.Projective.Complement

/-!
# Duality of Grassmannians

Let `P` be a finite projective module over a commutative ring `A`, of constant rank `k + l`. A
point `N ∈ G(k, P; A)` is a submodule with finite projective quotient of rank `k`; it is a direct
summand of `P`, finite projective of rank `l` (`Module.Grassmannian.rankAtStalk_toSubmodule`), so
the rank-`k` quotients of `P` are the rank-`l` subbundles of `P`. Restriction of functionals
`P^∨ → N^∨` is surjective with kernel the annihilator `N^⊥` of `N`, so `N^⊥` is a point of
`G(l, P^∨; A)` (`Module.Grassmannian.dualAnnihilator`): the rank-`l` subbundles of `P` are the
rank-`l` quotients of `P^∨`. Conversely the coannihilator of a point of `G(l, P^∨; A)` is a point
of `G(k, P; A)` (`Module.Grassmannian.dualCoannihilator`), and the two constructions are inverse
bijections `G(k, P; A) ≃ G(l, P^∨; A)` (`Module.Grassmannian.dualEquiv`).

A perfect pairing `ω : P × P' → A` identifies `P'` with `P^∨` by `y ↦ ω(·, y)`, and this carries
the orthogonal of `N` to its annihilator. So the orthogonal of `N` is a point of `G(l, P'; A)`
(`Module.Grassmannian.orthogonal`), and it is the only point of `G(l, P'; A)` orthogonal to `N`
(`Module.Grassmannian.eq_orthogonal_iff`). For a perfect bilinear form on `P` it is the orthogonal
`LinearMap.BilinForm.orthogonal` (`Module.Grassmannian.toSubmodule_orthogonal`).

Both inverse laws come from `Module.Grassmannian.eq_of_le` in
`TauCeti/RingTheory/Grassmannian/Basic.lean`: two points of the same Grassmannian, one contained in
the other, are equal.

For a finite projective `R`-module `M` of constant rank `k + l` and an `R`-algebra `A`, composing
with the identification `A ⊗[R] M^∨ ≃ (A ⊗[R] M)^∨` gives a bijection
`G(k, A ⊗[R] M; A) ≃ G(l, A ⊗[R] M^∨; A)` (`Module.Grassmannian.baseChangeDualEquiv`), natural in
`A` (`Module.Grassmannian.baseChangeDualEquiv_map`). This is the isomorphism of Grassmannian
functors underlying the isomorphism of Grassmannian schemes `G(k, M) ≅ G(l, M^∨)` in
`TauCeti/AlgebraicGeometry/Grassmannian/Dual.lean`.

## Main definitions

* `Module.Grassmannian.dualAnnihilator h N`: the annihilator of `N ∈ G(k, P; A)`, a point of
  `G(l, P^∨; A)`.
* `Module.Grassmannian.dualCoannihilator h K`: the coannihilator of `K ∈ G(l, P^∨; A)`, a point
  of `G(k, P; A)`.
* `Module.Grassmannian.dualEquiv h`: the bijection `G(k, P; A) ≃ G(l, P^∨; A)`.
* `Module.Grassmannian.orthogonal h ω N`: for a perfect pairing `ω : P × P' → A`, the orthogonal
  of `N ∈ G(k, P; A)`, a point of `G(l, P'; A)`.
* `Module.Grassmannian.baseChangeDualEquiv h A`: the bijection
  `G(k, A ⊗[R] M; A) ≃ G(l, A ⊗[R] M^∨; A)`.

## Main results

* `Module.Grassmannian.eq_orthogonal_iff`: for a perfect pairing, a point of `G(l, P'; A)` is the
  orthogonal of `N` exactly when it is orthogonal to `N`, and then
  (`Module.Grassmannian.toSubmodule_orthogonal_le_iff`) exactly when it contains the orthogonal.
* `Module.Grassmannian.le_orthogonal_iff_eq`: for a perfect bilinear form on a module of rank
  `k + k`, an isotropic point of `G(k, P; A)` is its own orthogonal.
* `Module.Grassmannian.mem_baseChangeDualEquiv_iff` and
  `Module.Grassmannian.mem_baseChangeDualEquiv_symm_iff`: `baseChangeDualEquiv` and its inverse on
  points.
* `Module.Grassmannian.baseChangeDualEquiv_map`: naturality of `baseChangeDualEquiv`.
* `Module.Grassmannian.orthogonal_map`: naturality of the orthogonal for the base changes of a
  perfect bilinear form.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.
* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the Grassmannian
  functor.
-/

public section

universe u v w

open TensorProduct

namespace Module.Grassmannian

variable {A : Type*} [CommRing A] {P : Type*} [AddCommGroup P] [Module A P] {k l : ℕ}
  {P' : Type*} [AddCommGroup P'] [Module A P']

section Dual

variable [Module.Finite A P] [Module.Projective A P]

/-- **The annihilator of a point.** If `P` is finite projective of constant rank `k + l`, the
annihilator `N^⊥ ⊆ P^∨` of `N ∈ G(k, P; A)` is a point of `G(l, P^∨; A)`: it is the kernel of the
surjective restriction `P^∨ → N^∨` onto a finite projective module of rank `l`. -/
noncomputable def dualAnnihilator (h : ∀ p, rankAtStalk (R := A) P p = k + l) (N : G(k, P; A)) :
    G(l, Module.Dual A P; A) :=
  ofSurjective N.toSubmodule.dualRestrict Submodule.dualRestrict_surjective_of_projective_quotient
    fun p ↦ by
      rw [TauCeti.Module.rankAtStalk_dual]
      exact rankAtStalk_toSubmodule h N p

@[simp]
theorem toSubmodule_dualAnnihilator (h : ∀ p, rankAtStalk (R := A) P p = k + l)
    (N : G(k, P; A)) :
    (N.dualAnnihilator h).toSubmodule = N.toSubmodule.dualAnnihilator := by
  rw [dualAnnihilator, toSubmodule_ofSurjective, Submodule.dualRestrict_ker_eq_dualAnnihilator]

/-- **The coannihilator of a point.** If `P` is finite projective of constant rank `k + l`, the
coannihilator `K^⊥ ⊆ P` of `K ∈ G(l, P^∨; A)`, the vectors killed by every functional in `K`, is a
point of `G(k, P; A)`: it corresponds to the annihilator of `K` under `P ≃ P^∨∨`. -/
noncomputable def dualCoannihilator (h : ∀ p, rankAtStalk (R := A) P p = k + l)
    (K : G(l, Module.Dual A P; A)) : G(k, P; A) :=
  (Module.evalEquiv A P).symm.grassmannianCongr <| K.dualAnnihilator fun p ↦ by
    rw [TauCeti.Module.rankAtStalk_dual, h, Nat.add_comm]

@[simp]
theorem toSubmodule_dualCoannihilator (h : ∀ p, rankAtStalk (R := A) P p = k + l)
    (K : G(l, Module.Dual A P; A)) :
    (K.dualCoannihilator h).toSubmodule = K.toSubmodule.dualCoannihilator := by
  ext x
  simp [dualCoannihilator, Submodule.mem_map_equiv, Submodule.mem_dualCoannihilator]

/-- **Duality of Grassmannians.** If `P` is finite projective of constant rank `k + l`, taking
annihilators identifies the rank-`k` quotients of `P` with the rank-`l` quotients of its dual
`P^∨`; the inverse takes coannihilators. -/
noncomputable def dualEquiv (h : ∀ p, rankAtStalk (R := A) P p = k + l) :
    G(k, P; A) ≃ G(l, Module.Dual A P; A) where
  toFun N := N.dualAnnihilator h
  invFun K := K.dualCoannihilator h
  left_inv N := (eq_of_le <| by
    simpa using N.toSubmodule.le_dualAnnihilator_dualCoannihilator).symm
  right_inv K := (eq_of_le <| by
    simpa using K.toSubmodule.le_dualCoannihilator_dualAnnihilator).symm

@[simp]
theorem dualEquiv_apply (h : ∀ p, rankAtStalk (R := A) P p = k + l) (N : G(k, P; A)) :
    dualEquiv h N = N.dualAnnihilator h :=
  (rfl)

@[simp]
theorem dualEquiv_symm_apply (h : ∀ p, rankAtStalk (R := A) P p = k + l)
    (K : G(l, Module.Dual A P; A)) :
    (dualEquiv h).symm K = K.dualCoannihilator h :=
  (rfl)

/-- **The orthogonal of a point for a perfect pairing.** If `P` is finite projective of constant
rank `k + l` and `ω : P × P' → A` is a perfect pairing, the orthogonal `{y | ∀ x ∈ N, ω x y = 0}`
of `N ∈ G(k, P; A)` is a point of `G(l, P'; A)`: it is the annihilator of `N` transported along
the isomorphism `P' ≃ P^∨`, `y ↦ ω(·, y)`. -/
noncomputable def orthogonal (h : ∀ p, rankAtStalk (R := A) P p = k + l)
    (ω : P →ₗ[A] P' →ₗ[A] A) [ω.IsPerfPair] (N : G(k, P; A)) : G(l, P'; A) :=
  (LinearMap.flip ω).toPerfPair.symm.grassmannianCongr (N.dualAnnihilator h)

/-- A vector of `P'` lies in the orthogonal of `N` exactly when `ω` pairs it to zero with `N`. -/
@[simp]
theorem mem_toSubmodule_orthogonal (h : ∀ p, rankAtStalk (R := A) P p = k + l)
    (ω : P →ₗ[A] P' →ₗ[A] A) [ω.IsPerfPair] (N : G(k, P; A)) {y : P'} :
    y ∈ (N.orthogonal h ω).toSubmodule ↔ ∀ x ∈ N.toSubmodule, ω x y = 0 := by
  simp [orthogonal, Submodule.mem_map_equiv, Submodule.mem_dualAnnihilator]

/-- For a perfect bilinear form `ω` on `P`, the orthogonal of `N` is `ω.orthogonal N`. -/
@[simp]
theorem toSubmodule_orthogonal (h : ∀ p, rankAtStalk (R := A) P p = k + l)
    (ω : LinearMap.BilinForm A P) [ω.IsPerfPair] (N : G(k, P; A)) :
    (N.orthogonal h ω).toSubmodule = ω.orthogonal N.toSubmodule := by
  ext y
  rw [mem_toSubmodule_orthogonal, LinearMap.BilinForm.mem_orthogonal_iff]

/-- **The orthogonal is the only complementary point orthogonal to `N`.** For a perfect pairing
`ω : P × P' → A` with `P` of constant rank `k + l`, a point `N'` of `G(l, P'; A)` is the orthogonal
of `N ∈ G(k, P; A)` exactly when `ω` vanishes on `N × N'`. -/
theorem eq_orthogonal_iff (h : ∀ p, rankAtStalk (R := A) P p = k + l)
    (ω : P →ₗ[A] P' →ₗ[A] A) [ω.IsPerfPair] (N : G(k, P; A)) (N' : G(l, P'; A)) :
    N' = N.orthogonal h ω ↔ ∀ x ∈ N.toSubmodule, ∀ y ∈ N'.toSubmodule, ω x y = 0 := by
  refine ⟨?_, fun H ↦ eq_of_le fun y hy ↦ ?_⟩
  · rintro rfl x hx y hy
    exact (mem_toSubmodule_orthogonal h ω N).1 hy x hx
  · exact (mem_toSubmodule_orthogonal h ω N).2 fun x hx ↦ H x hx y hy

/-- For a perfect pairing `ω : P × P' → A` with `P` of constant rank `k + l`, a point `N'` of
`G(l, P'; A)` contains the orthogonal of a point `N` of `G(k, P; A)` exactly when it is orthogonal
to `N`. -/
theorem toSubmodule_orthogonal_le_iff (h : ∀ p, rankAtStalk (R := A) P p = k + l)
    (ω : P →ₗ[A] P' →ₗ[A] A) [ω.IsPerfPair] (N : G(k, P; A)) (N' : G(l, P'; A)) :
    (N.orthogonal h ω).toSubmodule ≤ N'.toSubmodule ↔
      ∀ x ∈ N.toSubmodule, ∀ y ∈ N'.toSubmodule, ω x y = 0 := by
  rw [← eq_orthogonal_iff h]
  exact ⟨fun H ↦ (eq_of_le H).symm, fun H ↦ H ▸ le_rfl⟩

/-- **Isotropic points of half the rank are Lagrangian.** For a perfect bilinear form `ω` on a
module of constant rank `k + k`, a point of `G(k, P; A)` is contained in its orthogonal exactly
when it is equal to it. -/
theorem le_orthogonal_iff_eq (h : ∀ p, rankAtStalk (R := A) P p = k + k)
    (ω : LinearMap.BilinForm A P) [ω.IsPerfPair] (N : G(k, P; A)) :
    N.toSubmodule ≤ ω.orthogonal N.toSubmodule ↔ N.toSubmodule = ω.orthogonal N.toSubmodule := by
  refine ⟨fun hN ↦ ?_, fun hN ↦ hN.le⟩
  rw [← toSubmodule_orthogonal h] at hN ⊢
  exact congrArg _ (eq_of_le hN)

end Dual

section BaseChange

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

open TauCeti.Module.Dual

variable [Module.Finite R M] [Module.Projective R M]

variable (A) in
/-- **Duality of Grassmannian functors.** If `M` is finite projective of constant rank `k + l`
over `R`, then for every `R`-algebra `A` the points of `G(k, M)` over `A` correspond to the
points of `G(l, M^∨)` over `A`: a point `N` goes to its annihilator in
`(A ⊗[R] M)^∨ ≃ A ⊗[R] M^∨` (`Module.Grassmannian.mem_baseChangeDualEquiv_iff`), and its inverse
takes coannihilators (`Module.Grassmannian.mem_baseChangeDualEquiv_symm_iff`). The bijection is
natural in `A` (`Module.Grassmannian.baseChangeDualEquiv_map`). -/
noncomputable def baseChangeDualEquiv (h : ∀ p, rankAtStalk (R := R) M p = k + l) :
    G(k, A ⊗[R] M; A) ≃ G(l, A ⊗[R] Module.Dual R M; A) :=
  (dualEquiv fun p ↦ (rankAtStalk_baseChange p).trans (h _)).trans
    (baseChangeEvaluationEquiv (R := R) (A := A) (M := M)).symm.grassmannianCongr

/-- **`baseChangeDualEquiv` on points.** An element `ξ` of `A ⊗[R] M^∨` lies in the point
corresponding to `N` exactly when it kills `N` under the pairing of `A ⊗[R] M^∨` with
`A ⊗[R] M`. -/
@[simp]
theorem mem_baseChangeDualEquiv_iff (h : ∀ p, rankAtStalk (R := R) M p = k + l)
    (N : G(k, A ⊗[R] M; A)) (ξ : A ⊗[R] Module.Dual R M) :
    ξ ∈ (baseChangeDualEquiv A h N).toSubmodule ↔
      ∀ x ∈ N.toSubmodule, baseChangeEvaluation (R := R) (M := M) (A := A) ξ x = 0 := by
  simp [baseChangeDualEquiv, Submodule.mem_map_equiv]

/-- **The inverse of `baseChangeDualEquiv` on points.** An element `x` of `A ⊗[R] M` lies in the
point corresponding to `K` exactly when every `ξ ∈ K` kills it under the pairing of `A ⊗[R] M^∨`
with `A ⊗[R] M`. -/
@[simp]
theorem mem_baseChangeDualEquiv_symm_iff (h : ∀ p, rankAtStalk (R := R) M p = k + l)
    (K : G(l, A ⊗[R] Module.Dual R M; A)) (x : A ⊗[R] M) :
    x ∈ ((baseChangeDualEquiv A h).symm K).toSubmodule ↔
      ∀ ξ ∈ K.toSubmodule, baseChangeEvaluation (R := R) (M := M) (A := A) ξ x = 0 := by
  simp only [baseChangeDualEquiv, Equiv.symm_trans, LinearEquiv.grassmannianCongr_symm,
    LinearEquiv.symm_symm, Equiv.trans_apply, dualEquiv_symm_apply, toSubmodule_dualCoannihilator,
    LinearEquiv.toSubmodule_grassmannianCongr_apply, Submodule.mem_dualCoannihilator,
    Submodule.mem_map_equiv]
  -- reindex the functionals on `A ⊗[R] M` by `A ⊗[R] M^∨` along `baseChangeEvaluationEquiv`
  refine ⟨fun H ξ hξ ↦ ?_, fun H φ hφ ↦ ?_⟩
  · have := H (baseChangeEvaluationEquiv ξ) (by rwa [LinearEquiv.symm_apply_apply])
    rwa [baseChangeEvaluationEquiv_apply] at this
  · have := H _ hφ
    rwa [← baseChangeEvaluationEquiv_apply, LinearEquiv.apply_symm_apply] at this

/-- **Naturality of `baseChangeDualEquiv`.** For `f : A →ₐ[R] B`, the point corresponding to the
base change of `N` is the base change of the point corresponding to `N`. -/
theorem baseChangeDualEquiv_map (h : ∀ p, rankAtStalk (R := R) M p = k + l) (f : A →ₐ[R] B)
    (N : G(k, A ⊗[R] M; A)) :
    baseChangeDualEquiv B h (map f N) = map f (baseChangeDualEquiv A h N) := by
  refine (eq_of_le ?_).symm
  rw [map_toSubmodule_eq_span, Submodule.span_le]
  rintro _ ⟨ξ, hξ, rfl⟩
  rw [SetLike.mem_coe, mem_baseChangeDualEquiv_iff, map_toSubmodule_eq_span]
  intro y hy
  refine (Submodule.span_le (p := LinearMap.ker (baseChangeEvaluation (R := R) (M := M) (A := B)
    (f.toLinearMap.rTensor _ ξ))).2 ?_) hy
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.baseChangeEvaluation_rTensor,
    (mem_baseChangeDualEquiv_iff h N ξ).1 hξ x hx, map_zero]

/-- **Naturality of the inverse of `baseChangeDualEquiv`.** -/
theorem baseChangeDualEquiv_symm_map (h : ∀ p, rankAtStalk (R := R) M p = k + l)
    (f : A →ₐ[R] B) (K : G(l, A ⊗[R] Module.Dual R M; A)) :
    (baseChangeDualEquiv B h).symm (map f K) = map f ((baseChangeDualEquiv A h).symm K) := by
  rw [Equiv.symm_apply_eq, baseChangeDualEquiv_map, Equiv.apply_symm_apply]

/-- **Naturality of the orthogonal.** Let `ω` be a perfect bilinear form on a finite projective
module `M` of constant rank `k + l`. For `f : A →ₐ[R] B` and `N ∈ G(k, A ⊗[R] M; A)`, the
orthogonal of the base change of `N` for the base change of `ω` to `B` is the base change of the
orthogonal of `N` for the base change of `ω` to `A`. -/
theorem orthogonal_map (ω : LinearMap.BilinForm R M) [ω.IsPerfPair]
    (hA : ∀ p, rankAtStalk (R := A) (A ⊗[R] M) p = k + l)
    (hB : ∀ p, rankAtStalk (R := B) (B ⊗[R] M) p = k + l) (f : A →ₐ[R] B)
    (N : G(k, A ⊗[R] M; A)) :
    (map f N).orthogonal hB (ω.baseChange B) = map f (N.orthogonal hA (ω.baseChange A)) := by
  refine ((eq_orthogonal_iff hB _ _ _).2 ?_).symm
  -- both points are orthogonal over `B` because their pairing locus is the image of `⊥`
  rw [← pairingLocus_eq_bot_iff, pairingLocus_map, (pairingLocus_eq_bot_iff _ _ _).2
    fun x hx y hy ↦ (mem_toSubmodule_orthogonal hA _ N).1 hy x hx, Ideal.map_bot]

variable {k' l' : ℕ}

/-- Annihilators reverse containment of two subbundles, also when their ranks differ. -/
@[simp]
theorem toSubmodule_baseChangeDualEquiv_le_iff (h : ∀ p, rankAtStalk (R := R) M p = k + l)
    (h' : ∀ p, rankAtStalk (R := R) M p = k' + l')
    (N : G(k, A ⊗[R] M; A)) (P : G(k', A ⊗[R] M; A)) :
    (baseChangeDualEquiv A h' P).toSubmodule ≤ (baseChangeDualEquiv A h N).toSubmodule ↔
      N.toSubmodule ≤ P.toSubmodule := by
  constructor
  · intro hle x hx
    rw [← (baseChangeDualEquiv A h').symm_apply_apply P, mem_baseChangeDualEquiv_symm_iff]
    intro ξ hξ
    exact (mem_baseChangeDualEquiv_iff h N ξ).1 (hle hξ) x hx
  · intro hle ξ hξ
    rw [mem_baseChangeDualEquiv_iff]
    intro x hx
    exact (mem_baseChangeDualEquiv_iff h' P ξ).1 hξ x (hle hx)

variable {S : Type*} [CommRing S] [Algebra R S] {V : Type*} [AddCommGroup V]
  [Module S V] [Module R V] [IsScalarTower R S V] [Module.Finite S V] [Module.Projective S V]
  [Algebra S A] [IsScalarTower R S A] {f : M →ₗ[R] V} (hf : IsBaseChange S f)

/-- The bijection of Grassmannian points along a change of base ring commutes with the
annihilator bijection, using the dual of the module base change. -/
theorem _root_.IsBaseChange.grassmannianEquiv_baseChangeDualEquiv
    (h : ∀ p, rankAtStalk (R := R) M p = k + l)
    (N : G(k, A ⊗[S] V; A)) :
    hf.dual_of_finite_projective.grassmannianEquiv A
        (baseChangeDualEquiv A (fun p ↦ (Module.rankAtStalk_isBaseChange hf p).trans (h _)) N) =
      baseChangeDualEquiv A h (hf.grassmannianEquiv A N) := by
  refine eq_of_le ?_
  rw [IsBaseChange.toSubmodule_grassmannianEquiv]
  rintro _ ⟨ξ, hξ, rfl⟩
  rw [mem_baseChangeDualEquiv_iff]
  intro x hx
  rw [IsBaseChange.toSubmodule_grassmannianEquiv] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact (hf.baseChangeEvaluation_cancelBaseChange hf.dual_of_finite_projective ξ y).trans
    ((mem_baseChangeDualEquiv_iff _ _ _).mp hξ y hy)

end BaseChange

end Module.Grassmannian
