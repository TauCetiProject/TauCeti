/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.RingTheory.Derivation.DifferentialOperator
import Mathlib.RingTheory.Finiteness.Projective
import TauCeti.RingTheory.Derivation.PrincipalSymbol

/-!
# Differential operators are determined by finitely many values

Let `A` be a commutative algebra over a commutative `ℚ`-algebra `R`, and let `M` and `N` be
`A`-modules with `M` finite and projective. Suppose that there are finitely many elements `fᵢ` of
`A` and derivations `Xᵢ` of `A` with

`δ g = ∑ᵢ Xᵢ(g) δ(fᵢ)` for every derivation `δ : A → N` and every `g : A`.

This holds for the smooth functions on a compact manifold and the sections of a vector bundle, with
`fᵢ` cut-off coordinate functions and `Xᵢ` cut-off coordinate vector fields. Then the differential
operators `P : M → N` of order at most `m` (`TauCeti.differentialOperators`) are determined by their
values at finitely many elements `wⱼ` of `M`, through a formula that is the same for all of them:
there are differential operators `Dⱼ : M → A` of order at most `m` with

`P u = ∑ⱼ Dⱼ(u) P(wⱼ)`

for every `P` of order at most `m` and every `u`
(`TauCeti.exists_forall_mem_differentialOperators_apply_eq_sum`). For `m = 0` this is the expansion
of `u` in a dual basis of the finite projective module `M`. In general it says that the module of
`m`-jets of `M`, as seen by operators into `N`, has a finite dual basis made of jets of elements of
`M`. So a family of operators `P` is a combination of finitely many fixed operators whose
coefficients are the values `P(wⱼ)`.

## The argument

Write `[P, g] = P ∘ g - g ∘ P` (`TauCeti.smulCommutator`), and let `∇ᵢ : M → M` be linear maps with
`[∇ᵢ, g] = Xᵢ(g)`, which exist since `M` is projective
(`TauCeti.exists_forall_smulCommutator_eq_smul_id`). For `P` of order at most `m + 1` the *Euler
identity* says that

`(m + 1) P - ∑ᵢ [P, fᵢ] ∘ ∇ᵢ`

has order at most `m` (`TauCeti.nsmul_sub_sum_smulCommutator_comp_mem_differentialOperators`): the
symbol of `P` is a homogeneous polynomial of degree `m + 1`, and `[P, fᵢ]` is its derivative in the
`i`-th direction. The commutators `[P, fᵢ]` have order at most `m` too, so dividing by `m + 1`
gives the expansion for order `m + 1` from the one for order `m`.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Quatrième partie, §16.8.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, §§12, 19.
-/

public section

namespace TauCeti

section Euler

variable {R A M N ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  [Fintype ι] {f : ι → A} {X : ι → Derivation R A A}

/-- The commutators of a first-order operator with multiplications are a derivation in the
multiplier, so they are determined by the commutators with the `fᵢ`. -/
private theorem smulCommutator_eq_sum_smul_of_mem_one
    (hX : ∀ (δ : Derivation R A N) (g : A), δ g = ∑ i, X i g • δ (f i)) {P : M →ₗ[R] N}
    (hP : P ∈ differentialOperators R A M N 1) (g : A) :
    smulCommutator R g P = ∑ i, X i g • smulCommutator R (f i) P := by
  ext u
  have h := hX ((LinearMap.applyₗ u).compDer (commutatorSymbolDerivation ⟨P, hP⟩ 0 0)) g
  simpa using h

/-- For an operator `P` of order at most `m + 2`, the commutator `[P, g]` is
`∑ᵢ Xᵢ(g) [P, fᵢ]` up to an operator of order at most `m`. -/
private theorem smulCommutator_sub_sum_smul_mem
    (hX : ∀ (δ : Derivation R A N) (g : A), δ g = ∑ i, X i g • δ (f i)) {m : ℕ} {P : M →ₗ[R] N}
    (hP : P ∈ differentialOperators R A M N (m + 2)) (g : A) :
    smulCommutator R g P - ∑ i, X i g • smulCommutator R (f i) P ∈
      differentialOperators R A M N m := by
  -- Commuting with a further multiplication replaces `P` by `[P, h]`.
  have key (h : A) : smulCommutator R h
      (smulCommutator R g P - ∑ i, X i g • smulCommutator R (f i) P) =
      smulCommutator R g (smulCommutator R h P) -
        ∑ i, X i g • smulCommutator R (f i) (smulCommutator R h P) := by
    simp only [map_sub, map_sum, smulCommutator_apply_smul, smulCommutator_comm h]
  induction m generalizing P with
  | zero =>
    refine mem_differentialOperators_zero_iff_smulCommutator.2 fun h ↦ ?_
    rw [key, sub_eq_zero]
    exact smulCommutator_eq_sum_smul_of_mem_one hX (smulCommutator_mem_differentialOperators hP h) g
  | succ m ih =>
    refine mem_differentialOperators_succ_iff.2 fun h ↦ ?_
    rw [key]
    exact ih (smulCommutator_mem_differentialOperators hP h) fun _ ↦ by
      simp only [map_sub, map_sum, smulCommutator_apply_smul, smulCommutator_comm]

/-- **The Euler identity for differential operators.** Let `fᵢ` be finitely many elements of `A`
and `Xᵢ` derivations of `A` such that `δ g = ∑ᵢ Xᵢ(g) δ(fᵢ)` for every derivation `δ : A → N`, and
let `∇ᵢ : M → M` be linear maps with `∇ᵢ (g u) = g ∇ᵢ u + Xᵢ(g) u`. If `P : M → N` is a
differential operator of order at most `m + 1`, then `(m + 1) P - ∑ᵢ [P, fᵢ] ∘ ∇ᵢ` has order at most
`m`. -/
theorem nsmul_sub_sum_smulCommutator_comp_mem_differentialOperators
    (hX : ∀ (δ : Derivation R A N) (g : A), δ g = ∑ i, X i g • δ (f i)) {nabla : ι → M →ₗ[R] M}
    (hnabla : ∀ i g, smulCommutator R g (nabla i) = X i g • LinearMap.id) {m : ℕ} {P : M →ₗ[R] N}
    (hP : P ∈ differentialOperators R A M N (m + 1)) :
    (m + 1) • P - ∑ i, smulCommutator R (f i) P ∘ₗ nabla i ∈ differentialOperators R A M N m := by
  -- `[[P, fᵢ] ∘ ∇ᵢ, g] = [P, fᵢ] ∘ Xᵢ(g) + [[P, g], fᵢ] ∘ ∇ᵢ`, and `[P, fᵢ]` commutes with `Xᵢ(g)`
  -- up to the second commutator `[[P, fᵢ], Xᵢ(g)]`.
  have key (g : A) (Q : M →ₗ[R] N) (k : ℕ) : smulCommutator R g
      ((k + 1) • Q - ∑ i, smulCommutator R (f i) Q ∘ₗ nabla i) =
      (k • smulCommutator R g Q - ∑ i, smulCommutator R (f i) (smulCommutator R g Q) ∘ₗ nabla i) +
        (smulCommutator R g Q - ∑ i, X i g • smulCommutator R (f i) Q) -
          ∑ i, smulCommutator R (X i g) (smulCommutator R (f i) Q) := by
    have h (i : ι) : smulCommutator R (f i) Q ∘ₗ (X i g • LinearMap.id) =
        X i g • smulCommutator R (f i) Q + smulCommutator R (X i g) (smulCommutator R (f i) Q) := by
      ext u
      simp
    simp only [map_sub, map_sum, map_add, map_nsmul, smulCommutator_comp, hnabla, h,
      smulCommutator_comm g, Finset.sum_add_distrib, succ_nsmul]
    abel
  induction m generalizing P with
  | zero =>
    refine mem_differentialOperators_zero_iff_smulCommutator.2 fun g ↦ ?_
    have h2 (a b : A) : smulCommutator R a (smulCommutator R b P) = 0 :=
      smulCommutator_eq_zero_of_mem_differentialOperators_zero
        (smulCommutator_mem_differentialOperators hP b) a
    rw [key, ← smulCommutator_eq_sum_smul_of_mem_one hX hP g]
    simp [h2]
  | succ m ih =>
    refine mem_differentialOperators_succ_iff.2 fun g ↦ ?_
    rw [key]
    exact sub_mem (add_mem (ih (smulCommutator_mem_differentialOperators hP g))
      (smulCommutator_sub_sum_smul_mem hX hP g)) (Submodule.sum_mem _ fun i _ ↦
        smulCommutator_mem_differentialOperators (smulCommutator_mem_differentialOperators hP _) _)

end Euler

section Projective

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- **Connections on projective modules.** For a derivation `X` of `A` and a projective `A`-module
`M` there is a linear map `∇ : M → M` with `∇ (g u) = g ∇ u + X(g) u`. -/
theorem exists_forall_smulCommutator_eq_smul_id [Module.Projective A M] (X : Derivation R A A) :
    ∃ nabla : M →ₗ[R] M, ∀ g : A, smulCommutator R g nabla = X g • LinearMap.id := by
  -- Differentiate the coefficients in a dual basis.
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective A M)
  have hs' (u : M) : Finsupp.linearCombination A id (s u) = u := LinearMap.congr_fun hs u
  let D : (M →₀ A) →ₗ[R] M →₀ A := Finsupp.mapRange.linearMap (X : A →ₗ[R] A)
  refine ⟨(Finsupp.linearCombination A id).restrictScalars R ∘ₗ D ∘ₗ s.restrictScalars R,
    fun g ↦ LinearMap.ext fun u ↦ ?_⟩
  have h : D (g • s u) = g • D (s u) + X g • s u := by
    ext k
    simp [D, mul_comm]
  simp only [smulCommutator_apply_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    map_smul, h, map_add, hs', LinearMap.smul_apply, LinearMap.id_apply, add_sub_cancel_left]

/-- The map `P ↦ (u ↦ D(u) P(w))` on the linear maps `P : M → N`, for `D : M → A` and `w : M`. -/
private def valueExpansion (D : M →ₗ[R] A) (w : M) : Module.End R (M →ₗ[R] N) where
  toFun P := (LinearMap.toSpanSingleton A N (P w)).restrictScalars R ∘ₗ D
  map_add' P Q := by ext; simp
  map_smul' r P := by ext; simp [smul_comm r]

omit [Module A M] [IsScalarTower R A M] in
private theorem valueExpansion_apply_apply (D : M →ₗ[R] A) (w : M) (P : M →ₗ[R] N) (u : M) :
    valueExpansion D w P u = D u • P w := by
  simp [valueExpansion]

variable (R A M N) in
/-- The span of the maps `P ↦ (u ↦ D(u) P(w))` for `w : M` and `D : M → A` a differential operator
of order at most `m`. -/
private def valueExpansions (m : ℕ) : Submodule R (Module.End R (M →ₗ[R] N)) :=
  Submodule.span R {T | ∃ D ∈ differentialOperators R A M A m, ∃ w : M, valueExpansion D w = T}

private theorem valueExpansion_mem {m : ℕ} {D : M →ₗ[R] A}
    (hD : D ∈ differentialOperators R A M A m) (w : M) :
    valueExpansion D w ∈ valueExpansions R A M N m :=
  Submodule.subset_span ⟨D, hD, w, rfl⟩

private theorem valueExpansions_le_succ (m : ℕ) :
    valueExpansions R A M N m ≤ valueExpansions R A M N (m + 1) :=
  Submodule.span_mono fun _ ⟨D, hD, w, h⟩ ↦ ⟨D, differentialOperators_le_succ m hD, w, h⟩

/-- Expanding the commutator `[P, a]` in values of itself expands it in values of `P`. -/
private theorem mul_smulCommutator_mem_valueExpansions {m : ℕ} {T : Module.End R (M →ₗ[R] N)}
    (hT : T ∈ valueExpansions R A M N m) (a : A) :
    T * smulCommutator R a ∈ valueExpansions R A M N m := by
  induction hT using Submodule.span_induction with
  | mem T h =>
    obtain ⟨D, hD, w, rfl⟩ := h
    have h : valueExpansion D w * smulCommutator R a =
        valueExpansion D (a • w) - valueExpansion (N := N) (a • D) w := by
      ext P u
      simp [valueExpansion_apply_apply, smul_sub, smul_smul, mul_comm a]
    rw [h]
    exact sub_mem (valueExpansion_mem hD _)
      (valueExpansion_mem (smul_mem_differentialOperators a hD) _)
  | zero => simp
  | add T T' _ _ hT hT' => rw [add_mul]; exact add_mem hT hT'
  | smul r T _ hT => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hT

/-- Expanding `P ∘ ∇` in values of itself expands it in values of `P`. -/
private theorem mul_lcomp_mem_valueExpansions {m : ℕ} {T : Module.End R (M →ₗ[R] N)}
    (hT : T ∈ valueExpansions R A M N m) (nabla : M →ₗ[R] M) :
    T * LinearMap.lcomp R N nabla ∈ valueExpansions R A M N m := by
  induction hT using Submodule.span_induction with
  | mem T h =>
    obtain ⟨D, hD, w, rfl⟩ := h
    have h : valueExpansion D w * LinearMap.lcomp R N nabla = valueExpansion D (nabla w) := by
      ext P u
      simp [valueExpansion_apply_apply]
    rw [h]
    exact valueExpansion_mem hD _
  | zero => simp
  | add T T' _ _ hT hT' => rw [add_mul]; exact add_mem hT hT'
  | smul r T _ hT => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hT

/-- Composing an expansion with a first-order operator `∇` raises its order by one. -/
private theorem lcomp_mul_mem_valueExpansions {m : ℕ} {T : Module.End R (M →ₗ[R] N)}
    (hT : T ∈ valueExpansions R A M N m) {nabla : M →ₗ[R] M}
    (hnabla : nabla ∈ differentialOperators R A M M 1) :
    LinearMap.lcomp R N nabla * T ∈ valueExpansions R A M N (m + 1) := by
  induction hT using Submodule.span_induction with
  | mem T h =>
    obtain ⟨D, hD, w, rfl⟩ := h
    have h : LinearMap.lcomp R N nabla * valueExpansion D w = valueExpansion (D ∘ₗ nabla) w := by
      ext P u
      simp [valueExpansion_apply_apply]
    rw [h]
    exact valueExpansion_mem (comp_mem_differentialOperators hD hnabla) _
  | zero => simp
  | add T T' _ _ hT hT' => rw [mul_add]; exact add_mem hT hT'
  | smul r T _ hT => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hT

/-- Some combination of the maps `P ↦ (u ↦ D(u) P(w))`, with `D` of order at most `m`, fixes every
differential operator `P` of order at most `m`. -/
private theorem exists_mem_valueExpansions_forall_apply_eq [Algebra ℚ R] [Module.Finite A M]
    [Module.Projective A M] {ι : Type*} [Fintype ι] {f : ι → A} {X : ι → Derivation R A A}
    (hX : ∀ (δ : Derivation R A N) (g : A), δ g = ∑ i, X i g • δ (f i)) (m : ℕ) :
    ∃ T ∈ valueExpansions R A M N m, ∀ P ∈ differentialOperators R A M N m, T P = P := by
  classical
  induction m with
  | zero =>
    -- Expand the argument in a dual basis.
    obtain ⟨n, p, s, -, -, hps⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
    refine ⟨∑ k, valueExpansion ((LinearMap.proj k ∘ₗ s).restrictScalars R) (p (Pi.single k 1)),
      Submodule.sum_mem _ fun k _ ↦
        valueExpansion_mem (LinearMap.restrictScalars_mem_differentialOperators_zero _) _,
      fun P hP ↦ LinearMap.ext fun u ↦ ?_⟩
    have hu : u = ∑ k, s u k • p (Pi.single k 1) := by
      conv_lhs => rw [← LinearMap.id_apply (R := A) u, ← hps, LinearMap.comp_apply,
        pi_eq_sum_univ' (s u), map_sum]
      simp
    conv_rhs => rw [hu, map_sum]
    simp [valueExpansion_apply_apply, mem_differentialOperators_zero_iff.1 hP]
  | succ m ih =>
    obtain ⟨T, hT, hTP⟩ := ih
    choose nabla hnabla using fun i ↦ exists_forall_smulCommutator_eq_smul_id (M := M) (X i)
    have hnabla₁ (i : ι) : nabla i ∈ differentialOperators R A M M 1 :=
      mem_differentialOperators_succ_iff.2 fun g ↦ by
        rw [hnabla]
        exact smul_mem_differentialOperators _
          (LinearMap.restrictScalars_mem_differentialOperators_zero LinearMap.id)
    -- Expand both terms of `(m + 1) P = ∑ᵢ [P, fᵢ] ∘ ∇ᵢ + ((m + 1) P - ∑ᵢ [P, fᵢ] ∘ ∇ᵢ)`.
    refine ⟨algebraMap ℚ R (m + 1 : ℚ)⁻¹ •
      (∑ i, LinearMap.lcomp R N (nabla i) * (T * smulCommutator R (f i)) +
        ((m + 1) • T - ∑ i, T * LinearMap.lcomp R N (nabla i) * smulCommutator R (f i))),
      Submodule.smul_mem _ _ (add_mem (Submodule.sum_mem _ fun i _ ↦
        lcomp_mul_mem_valueExpansions (mul_smulCommutator_mem_valueExpansions hT _) (hnabla₁ i))
        (valueExpansions_le_succ m (sub_mem (nsmul_mem hT _) (Submodule.sum_mem _ fun i _ ↦
          mul_smulCommutator_mem_valueExpansions (mul_lcomp_mem_valueExpansions hT _) _)))),
      fun P hP ↦ ?_⟩
    have h₁ (i : ι) : T (smulCommutator R (f i) P) = smulCommutator R (f i) P :=
      hTP _ (smulCommutator_mem_differentialOperators hP _)
    have h₂ := hTP _ (nsmul_sub_sum_smulCommutator_comp_mem_differentialOperators hX hnabla hP)
    have h₃ : ∑ i, smulCommutator R (f i) P ∘ₗ nabla i +
        ((m + 1) • T P - ∑ i, T (smulCommutator R (f i) P ∘ₗ nabla i)) = (m + 1) • P := by
      rw [← map_nsmul, ← map_sum, ← map_sub, h₂, add_sub_cancel]
    have h₄ : (algebraMap ℚ R (m + 1 : ℚ)⁻¹) * ((m + 1 : ℕ) : R) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, Nat.cast_succ,
        inv_mul_cancel₀ (by positivity), map_one]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply,
      mul_apply_eq_comp, h₁]
    refine (congrArg _ h₃).trans ?_
    rw [← Nat.cast_smul_eq_nsmul R, smul_smul, h₄, one_smul]

/-- **Differential operators are determined by finitely many values.** Let `M` be a finite
projective `A`-module, and let `fᵢ` be finitely many elements of `A` and `Xᵢ` derivations of `A`
such that `δ g = ∑ᵢ Xᵢ(g) δ(fᵢ)` for every derivation `δ : A → N`. Then there are finitely many
elements `wⱼ` of `M` and differential operators `Dⱼ : M → A` of order at most `m` such that
`P u = ∑ⱼ Dⱼ(u) P(wⱼ)` for every differential operator `P : M → N` of order at most `m` and every
`u : M`. -/
theorem exists_forall_mem_differentialOperators_apply_eq_sum [Algebra ℚ R] [Module.Finite A M]
    [Module.Projective A M] {ι : Type*} [Fintype ι] {f : ι → A} {X : ι → Derivation R A A}
    (hX : ∀ (δ : Derivation R A N) (g : A), δ g = ∑ i, X i g • δ (f i)) (m : ℕ) :
    ∃ (k : ℕ) (D : Fin k → differentialOperators R A M A m) (w : Fin k → M),
      ∀ P ∈ differentialOperators R A M N m, ∀ u, P u = ∑ j, (D j).val u • P (w j) := by
  obtain ⟨T, hT, hTP⟩ := exists_mem_valueExpansions_forall_apply_eq (M := M) hX m
  obtain ⟨k, r, S, rfl⟩ := Submodule.mem_span_set'.1 hT
  choose D hD w hS using fun j ↦ (S j).property
  refine ⟨k, fun j ↦ r j • ⟨D j, hD j⟩, w, fun P hP u ↦ ?_⟩
  conv_lhs => rw [← hTP P hP]
  simp [← hS, valueExpansion_apply_apply]

end Projective

end TauCeti
