/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.AlgebraicTopology.Singular.Coefficients.FlatBaseChange
public import TauCeti.Geometry.Symplectic.Floer.NovikovRing
public import TauCeti.RingTheory.NovikovSeries.Flat

/-!
# Checks for the flatness of Novikov rings

The integral Floer Novikov ring `Λ_ℤ` is flat over `ℤ`, so singular homology with coefficients in
`Λ_ℤ` is `Λ_ℤ ⊗[ℤ] Hₙ(X; ℤ)`. This is the readout `H_{i+n}(X; Λ_ℤ) ≅ H_{i+n}(X; ℤ) ⊗ Λ_ℤ` of the
completed `c₁`-zero PSS comparison of Barraud–Damian–Humilière–Oancea over the integers.

Over a general coefficient ring the Novikov ring need not be flat. Let `k` be a nontrivial
commutative ring and `R = k ⊕ V` the trivial square-zero extension by the free module `V` on
`x₀, x₁, …`, so that `V² = 0`. On `ℤ` with the period `n ↦ n`, the series `∑ₙ₌₀^∞ xₙ₊₁ eⁿ` is
killed by `x₀`. If the Novikov ring were flat over `R`, the equational criterion would write it as
`∑ⱼ aⱼ yⱼ` with finitely many `aⱼ` killed by `x₀`, that is `aⱼ ∈ V`. Then every coefficient of
the sum lies in the `k`-span of the `aⱼ`, which misses `xₙ₊₁` for `n` large. This is the argument
by which the product `∏ₙ R` is not flat (`TauCeti.FlatPiChecks`), and `R` is not coherent.
-/

public section

noncomputable section

open AlgebraicTopology TensorProduct

namespace TauCeti.NovikovSeries.FlatExamples

/-- The integral Floer Novikov ring is flat over `ℤ`. -/
example {S : Type*} [AddGroup S] (ω : S →+ ℝ) (c : S →+ ℤ) :
    Module.Flat ℤ (Floer.NovikovRing ℤ ω c) :=
  inferInstance

/-- Singular homology with coefficients in the integral Floer Novikov ring `Λ_ℤ` is the extension
of scalars of integral singular homology: `Λ_ℤ ⊗[ℤ] Hₙ(X; ℤ) ≅ Hₙ(X; Λ_ℤ)`. -/
example {S : Type} [AddCommGroup S] (ω : S →+ ℝ) (c : S →+ ℤ) (X : TopCat.{0}) (n : ℕ) :
    ModuleCat.of (Floer.NovikovRing ℤ ω c)
        (Floer.NovikovRing ℤ ω c ⊗[ℤ] ((singularChains ℤ).obj X).homology n) ≅
      ((singularChains (Floer.NovikovRing ℤ ω c)).obj X).homology n :=
  singularHomologyTensorIso ℤ (Floer.NovikovRing ℤ ω c) X n

/-- Over the trivial square-zero extension `k ⊕ V` of a nontrivial commutative ring `k` by a free
module `V` of countable rank, the Novikov ring on `ℤ` with the period `n ↦ n` is not flat. -/
example (k : Type*) [CommRing k] [Nontrivial k] :
    ¬ Module.Flat (TrivSqZeroExt k (ℕ →₀ k))
      (NovikovSeries (TrivSqZeroExt k (ℕ →₀ k)) ℤ (Int.castAddHom ℝ)) := by
  classical
  intro _
  -- the relation `x₀ • ∑ₙ xₙ₊₁ eⁿ = 0`
  let x₀ : TrivSqZeroExt k (ℕ →₀ k) := .inr (Finsupp.single 0 1)
  let w : ℤ → TrivSqZeroExt k (ℕ →₀ k) := fun n ↦
    if 0 ≤ n then .inr (Finsupp.single (n.toNat + 1) 1) else 0
  have hw : BddBelow (Function.support w) :=
    ⟨0, fun n hn ↦ by_contra fun h ↦ hn (by simp [w, not_le.1 h])⟩
  let v : NovikovSeries (TrivSqZeroExt k (ℕ →₀ k)) ℤ (Int.castAddHom ℝ) :=
    ⟨w, (forall_finite_lt_iff_bddBelow_support w).2 hw⟩
  have hrel : ∑ _ : Unit, x₀ • v = 0 := by
    rw [Finset.univ_unique, Finset.sum_singleton]
    refine NovikovSeries.ext fun n ↦ ?_
    rw [coeff_smul, coeff_zero]
    by_cases hn : 0 ≤ n <;> simp [x₀, v, w, hn]
  obtain ⟨m, a, y, hv, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Unit ↦ x₀) (x := fun _ ↦ v) hrel
  -- every coefficient `a () j` is killed by `x₀`, so it lies in `V`
  have hfst (j : Fin m) : (a () j).fst = 0 := by
    simpa [x₀] using congrArg (fun r : TrivSqZeroExt k (ℕ →₀ k) ↦ r.snd 0) (ha j)
  -- choose `n` with `n + 1` outside the supports of the coefficients
  let S := Finset.univ.biUnion fun j ↦ (a () j).snd.support
  have hS (j : Fin m) : (a () j).snd (S.sup id + 1) = 0 := by
    refine Finsupp.notMem_support_iff.mp fun h ↦ ?_
    have hmem : S.sup id + 1 ∈ S := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩
    have : S.sup id + 1 ≤ S.sup id := Finset.le_sup (f := id) hmem
    omega
  have := congrArg (fun r : TrivSqZeroExt k (ℕ →₀ k) ↦ r.snd (S.sup id + 1))
    (congrArg (fun a ↦ a.coeff ((S.sup id : ℕ) : ℤ)) (hv ()))
  simp [v, w, coeff_sum, coeff_smul, TrivSqZeroExt.snd_sum, hfst, hS] at this

end TauCeti.NovikovSeries.FlatExamples
