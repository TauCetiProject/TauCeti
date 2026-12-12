/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem
public import TauCeti.LinearAlgebra.Projectivization.Hyperplane
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Basic
public import TauCeti.RepresentationTheory.Smooth.GeneralizedSteinberg

/-!
# Cocycles on tuples of hyperplanes

Let `K` be a topological field and `𝓗` the space `TauCeti.Hyperplane K ι` of linear hyperplanes
of `ι → K`, on which `GL ι K` acts by `g • H = g (H)`. For `r : ℕ`, the group `GL ι K` acts by
translation on the locally constant functions `f` on `𝓗^{r+1}` with values in an `R`-module `M`,
`(g • f)(H₀, …, H_r) = f(g⁻¹ H₀, …, g⁻¹ H_r)`. The *hyperplane cocycles* of degree `r` are the
functions `f` that satisfy the cocycle identity
`∑_{i=0}^{r+1} (-1)^i f(H₀, …, H_{i-1}, H_{i+1}, …, H_{r+1}) = 0` (the `i`-th entry omitted)
and vanish on every tuple whose equations are linearly dependent. They form a subrepresentation.

For `K` a finite extension of `ℚ_p` and `ι = Fin (d + 1)`, Schneider and Stuhler, and Iovita and
Spiess, identify the integral cocycles of degree `r ≤ d` with the generalized Steinberg
representation `Sp_r(ℤ)` of `GL_{d+1}(K)`; through this presentation the duals of the `Sp_r`
compute the cohomology of the Drinfeld half-spaces. This file proves the parts of that picture
that need no geometry of `K`:

* in degree `r ≥ card ι` every tuple of `r + 1` equations is dependent, so there are no nonzero
  cocycles (`TauCeti.hyperplaneCocycles_eq_bot`), matching the convention `Sp_r = 0` for `r > d`;
* every cocycle of positive degree is the coboundary of a function of one variable fewer,
  obtained by fixing the first hyperplane (`TauCeti.apply_eq_sum_cons_of_mem_hyperplaneCocycles`,
  through the cone identity `TauCeti.AlexanderSpanier.sum_neg_one_pow_smul_cons_comp_succAbove`);
  in degree `1` this reads `f(H₀, H₁) = f(H, H₁) - f(H, H₀)`;
* in degree `0` the cocycles are the constant functions, so they form `M` with the trivial action
  (`TauCeti.hyperplaneCocyclesZeroEquiv`), which is the generalized Steinberg representation for
  the set of all simple reflections (`TauCeti.nonempty_equiv_hyperplaneCocycles_zero`).

## Main definitions

* `TauCeti.hyperplaneCocycles R M K ι r`: the subrepresentation of hyperplane cocycles of degree
  `r` of the translation representation `TauCeti.locallyConstantRep`.
* `TauCeti.hyperplaneCocyclesZeroEquiv R M K ι`: the cocycles of degree `0` are `M` with the
  trivial action.

## References

* P. Schneider, U. Stuhler, *The cohomology of p-adic symmetric spaces*, Invent. Math. 105 (1991).
* A. Iovita, M. Spiess, *Logarithmic differential forms on p-adic symmetric spaces*, Duke Math. J.
  110 (2001).
* P. Colmez, G. Dospinescu, W. Nizioł, *Cohomology of p-adic Stein spaces*, Invent. Math. 219
  (2020), §5.4.1 and Proposition 5.6.
-/

public section

noncomputable section

open scoped LinearAlgebra.Projectivization

namespace TauCeti

section Semiring

variable (R M K ι : Type*) [Semiring R] [AddCommGroup M] [Module R M] [Field K] [TopologicalSpace K]
  [ContinuousAdd K] [ContinuousMul K] [Fintype ι] [DecidableEq ι]

/-- The **hyperplane cocycles** of degree `r`: the locally constant `f : 𝓗^{r+1} → M` with
`∑_{i=0}^{r+1} (-1)^i f(H₀, …, H_{i-1}, H_{i+1}, …, H_{r+1}) = 0` for all `H₀, …, H_{r+1}` and with
`f(H₀, …, H_r) = 0` whenever the equations of `H₀, …, H_r` are linearly dependent, as a
subrepresentation of the translation representation of `GL ι K`. -/
def hyperplaneCocycles (r : ℕ) :
    Subrepresentation (locallyConstantRep R (GL ι K) (Fin (r + 1) → Hyperplane K ι) M) where
  toSubmodule :=
    { carrier := {f | (∀ H : Fin (r + 2) → Hyperplane K ι,
          ∑ i : Fin (r + 2), (-1 : ℤ) ^ (i : ℕ) • f (H ∘ i.succAbove) = 0) ∧
        ∀ H : Fin (r + 1) → Hyperplane K ι,
          ¬ Projectivization.Independent (fun i ↦ (H i).toProjectivization) → f H = 0}
      add_mem' := fun {f f'} hf hf' ↦ ⟨fun H ↦ by
          simp [smul_add, Finset.sum_add_distrib, hf.1 H, hf'.1 H],
        fun H hH ↦ by simp [hf.2 H hH, hf'.2 H hH]⟩
      zero_mem' := ⟨fun H ↦ by simp, fun H _ ↦ rfl⟩
      smul_mem' := fun c f hf ↦ ⟨fun H ↦ by
          simp [smul_comm _ c, ← Finset.smul_sum, hf.1 H],
        fun H hH ↦ by simp [hf.2 H hH]⟩ }
  apply_mem_toSubmodule g f hf :=
    ⟨fun H ↦ by simpa [Pi.smul_comp] using hf.1 (g⁻¹ • H),
      fun H hH ↦ by rw [locallyConstantRep_apply]; exact hf.2 (g⁻¹ • H) (by simpa using hH)⟩

variable {R M K ι}

/-- Membership in the hyperplane cocycles: the cocycle identity and vanishing on tuples with
linearly dependent equations. -/
theorem mem_hyperplaneCocycles_iff {r : ℕ}
    {f : LocallyConstant (Fin (r + 1) → Hyperplane K ι) M} :
    f ∈ hyperplaneCocycles R M K ι r ↔
      (∀ H : Fin (r + 2) → Hyperplane K ι,
          ∑ i : Fin (r + 2), (-1 : ℤ) ^ (i : ℕ) • f (H ∘ i.succAbove) = 0) ∧
        ∀ H : Fin (r + 1) → Hyperplane K ι,
          ¬ Projectivization.Independent (fun i ↦ (H i).toProjectivization) → f H = 0 :=
  Iff.rfl

/-- In degree `r ≥ card ι`, any `r + 1` equations are linearly dependent, so **there are no
nonzero hyperplane cocycles**. -/
theorem hyperplaneCocycles_eq_bot {r : ℕ} (hr : Fintype.card ι < r + 1) :
    hyperplaneCocycles R M K ι r = ⊥ := by
  refine Subrepresentation.toSubmodule_injective <| (Submodule.eq_bot_iff _).2 fun f hf ↦
    LocallyConstant.ext fun H ↦ (mem_hyperplaneCocycles_iff.1 hf).2 H fun hH ↦ ?_
  have := (Projectivization.independent_iff.1 hH).fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at this
  omega

/-- **A hyperplane cocycle of positive degree is a coboundary**: fixing a hyperplane `H₀`, a
cocycle `f` of degree `r + 1` is the coboundary of `(H₁, …, H_{r+1}) ↦ f(H₀, H₁, …, H_{r+1})`. In
degree `1` this reads `f(H₀', H₁') = f(H₀, H₁') - f(H₀, H₀')`. -/
theorem apply_eq_sum_cons_of_mem_hyperplaneCocycles {r : ℕ}
    {f : LocallyConstant (Fin (r + 2) → Hyperplane K ι) M}
    (hf : f ∈ hyperplaneCocycles R M K ι (r + 1)) (H₀ : Hyperplane K ι)
    (H : Fin (r + 2) → Hyperplane K ι) :
    f H = ∑ i : Fin (r + 2), (-1 : ℤ) ^ (i : ℕ) • f (Fin.cons H₀ (H ∘ i.succAbove)) := by
  have h := AlexanderSpanier.sum_neg_one_pow_smul_cons_comp_succAbove f H₀ H
  rw [(mem_hyperplaneCocycles_iff.1 hf).1, eq_comm, sub_eq_zero] at h
  exact h

/-- **The hyperplane cocycles of degree `0` are the constant functions.** -/
theorem mem_hyperplaneCocycles_zero_iff {f : LocallyConstant (Fin 1 → Hyperplane K ι) M} :
    f ∈ hyperplaneCocycles R M K ι 0 ↔ ∃ m : M, f = LocallyConstant.const _ m := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · rcases isEmpty_or_nonempty (Hyperplane K ι) with h | ⟨⟨H₀⟩⟩
    · exact ⟨0, LocallyConstant.ext fun H ↦ (h.false (H 0)).elim⟩
    · refine ⟨f fun _ ↦ H₀, LocallyConstant.ext fun H ↦ ?_⟩
      -- The cocycle identity at `(H₀, H 0)` says `f (H 0) - f H₀ = 0`.
      have h : f H = f (Fin.cons H₀ H ∘ Fin.succAbove 1) := by
        simpa [Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using
          (mem_hyperplaneCocycles_iff.1 hf).1 (Fin.cons H₀ H)
      rw [h, LocallyConstant.coe_const, Function.const_apply]
      exact congrArg f (funext fun i ↦ by simp [Fin.fin_one_eq_zero i])
  · rintro ⟨m, rfl⟩
    refine mem_hyperplaneCocycles_iff.2 ⟨fun H ↦ by simp [Fin.sum_univ_two], fun H hH ↦ ?_⟩
    refine (hH ?_).elim
    rw [Projectivization.independent_iff,
      linearIndependent_unique_iff (ι := Fin 1) (v := Projectivization.rep ∘ _)]
    exact Projectivization.rep_ne_zero _

variable (R M K ι)

/-- **The hyperplane cocycles of degree `0` are `M` with the trivial action**, a value `m`
corresponding to the constant function `m`. -/
def hyperplaneCocyclesZeroEquiv [Nonempty ι] :
    (Representation.trivial R (GL ι K) M).Equiv (hyperplaneCocycles R M K ι 0).toRepresentation :=
  let H₀ : Hyperplane K ι :=
    Hyperplane.mk (Pi.single (Classical.arbitrary ι) 1) (by simp)
  .mk
    { toFun m := ⟨LocallyConstant.const _ m, mem_hyperplaneCocycles_zero_iff.2 ⟨m, rfl⟩⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun f := (f : LocallyConstant (Fin 1 → Hyperplane K ι) M) fun _ ↦ H₀
      left_inv _ := rfl
      right_inv f := Subtype.ext <| by
        obtain ⟨m, hm⟩ := mem_hyperplaneCocycles_zero_iff.1 f.property
        simp [hm] }
    fun g ↦ LinearMap.ext fun m ↦ Subtype.ext (locallyConstantRep_apply_const g m).symm

@[simp]
theorem coe_hyperplaneCocyclesZeroEquiv_apply [Nonempty ι] (m : M) :
    ((hyperplaneCocyclesZeroEquiv R M K ι m : hyperplaneCocycles R M K ι 0) :
      LocallyConstant (Fin 1 → Hyperplane K ι) M) = LocallyConstant.const _ m :=
  (rfl)

/-- The inverse of `TauCeti.hyperplaneCocyclesZeroEquiv` is evaluation at any tuple. -/
theorem hyperplaneCocyclesZeroEquiv_symm_apply [Nonempty ι] (f : hyperplaneCocycles R M K ι 0)
    (H : Fin 1 → Hyperplane K ι) :
    (hyperplaneCocyclesZeroEquiv R M K ι).symm f =
      (f : LocallyConstant (Fin 1 → Hyperplane K ι) M) H := by
  obtain ⟨m, hm⟩ := mem_hyperplaneCocycles_zero_iff.1 f.property
  have h := (hyperplaneCocyclesZeroEquiv R M K ι).apply_symm_apply f
  rw [Subtype.ext_iff, coe_hyperplaneCocyclesZeroEquiv_apply, hm] at h
  simpa [hm] using DFunLike.congr_fun h H

end Semiring

section Ring

variable (R M K ι : Type*) [Ring R] [AddCommGroup M] [Module R M] [Field K] [TopologicalSpace K]
  [ContinuousAdd K] [ContinuousMul K]

/-- **The degree-`0` case of the Schneider–Stuhler presentation**: for `J` the set of all simple
reflections of the standard Tits system of `GL_{d+1}(K)`, the generalized Steinberg
representation `Sp_J(M)` is isomorphic to the hyperplane cocycles of degree `0`, both being `M`
with the trivial action. -/
theorem nonempty_equiv_hyperplaneCocycles_zero [Nontrivial Kˣ] (d : ℕ) :
    Nonempty (((glTitsSystem K d).generalizedSteinberg R M Set.univ).Equiv
      (hyperplaneCocycles R M K (Fin (d + 1)) 0).toRepresentation) :=
  ⟨((glTitsSystem K d).generalizedSteinbergUnivEquiv R M).trans
    (hyperplaneCocyclesZeroEquiv R M K (Fin (d + 1)))⟩

end Ring

end TauCeti
