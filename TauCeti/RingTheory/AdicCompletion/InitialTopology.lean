/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.RingTheory.AdicCompletion.Algebra
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Module

import TauCeti.Topology.Discrete

/-!
# Adic topology on completions as an initial topology of discrete quotients

When `I` is a finitely generated ideal of a commutative ring `R`, the kernel of the evaluation map
`AdicCompletion I R → R ⧸ I ^ n` is the `n`-th power of the extended ideal
`I · AdicCompletion I R` (`AdicCompletion.ker_evalₐ_eq_map_pow`). Combining this with
`Ideal.adicTopology_eq_iInf_induced` and `Ideal.adicTopology_eq_iInf_induced_pow` shows that the
adic topology of the extended ideal on `AdicCompletion I R` coincides with the inverse-limit
topology induced by the evaluations into the discrete quotients `R ⧸ I ^ (n + 1)` (or `R ⧸ I ^ n`).
This identifies the topology on basic open sections of the formal spectrum with the adic topology
of completed localisations.

For any `R`-module `M`, the same argument uses `AdicCompletion.pow_smul_top_eq_ker_eval`
to identify the kernels of the evaluations on `AdicCompletion I M` with the submodules
`I ^ n • ⊤` of the completion.

## Main results

* `AdicCompletion.adicTopology_map_eq_iInf_induced`,
  `AdicCompletion.adicTopology_map_eq_iInf_induced_pow`: for finitely generated `I`, the adic
  topology of `I · AdicCompletion I R` is the initial topology of the evaluation maps
  `AdicCompletion I R → R ⧸ I ^ (n + 1)` (respectively `R ⧸ I ^ n`).

* `AdicCompletion.adicModuleTopology_eq_iInf_induced_eval`: for finitely generated `I` and any
  `R`-module `M`, the adic module topology on `AdicCompletion I M` is the initial topology of
  the evaluations into the discrete quotients `M ⧸ I ^ n • ⊤`.

## References

* N. Bourbaki, *Commutative Algebra*, Chapter III, §2, no. 12.
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. 0, §7.2 (7.2.1–7.2.2).
-/

public section

namespace AdicCompletion

variable {R : Type*} [CommRing R] {I : Ideal R}

private theorem induced_mk_map_pow_eq_induced_evalₐ (fg : I.FG) (n : ℕ) :
    TopologicalSpace.induced
        (Ideal.Quotient.mk ((I.map (algebraMap R (AdicCompletion I R))) ^ n)) ⊥ =
      TopologicalSpace.induced (evalₐ I n) ⊥ := by
  have hfun : (evalₐ I n : AdicCompletion I R → R ⧸ I ^ n) =
      (quotientMapPowAlgEquiv fg n ∘ Ideal.quotEquivOfEq (Ideal.map_pow _ I n).symm) ∘
        Ideal.Quotient.mk ((I.map (algebraMap R (AdicCompletion I R))) ^ n) := by
    ext x
    simp [Function.comp_apply, Ideal.quotEquivOfEq_mk]
  rw [hfun, ← induced_compose,
    TauCeti.induced_bot_of_injective
      ((quotientMapPowAlgEquiv fg n).injective.comp (Ideal.quotEquivOfEq _).injective)]

/-- For a finitely generated ideal `I`, the adic topology of the extended ideal
`I · AdicCompletion I R` is the initial topology induced by the evaluation maps
`AdicCompletion I R → R ⧸ I ^ (n + 1)` into the discrete quotients. -/
theorem adicTopology_map_eq_iInf_induced (fg : I.FG) :
    (I.map (algebraMap R (AdicCompletion I R))).adicTopology =
      ⨅ n : ℕ, TopologicalSpace.induced (evalₐ I (n + 1)) ⊥ := by
  rw [Ideal.adicTopology_eq_iInf_induced]
  exact iInf_congr fun n ↦ induced_mk_map_pow_eq_induced_evalₐ fg (n + 1)

/-- For a finitely generated ideal `I`, the adic topology of the extended ideal
`I · AdicCompletion I R` is the initial topology induced by all evaluation maps
`AdicCompletion I R → R ⧸ I ^ n` into the discrete quotients. -/
theorem adicTopology_map_eq_iInf_induced_pow (fg : I.FG) :
    (I.map (algebraMap R (AdicCompletion I R))).adicTopology =
      ⨅ n : ℕ, TopologicalSpace.induced (evalₐ I n) ⊥ := by
  rw [Ideal.adicTopology_eq_iInf_induced_pow]
  exact iInf_congr fun n ↦ induced_mk_map_pow_eq_induced_evalₐ fg n

/-- For a finitely generated ideal, the adic module topology on the completion is the
inverse-limit topology from the discrete quotients of the original module. -/
theorem adicModuleTopology_eq_iInf_induced_eval (M : Type*) [AddCommGroup M] [Module R M]
    (fg : I.FG) :
    I.adicModuleTopology (AdicCompletion I M) =
      ⨅ n : ℕ, TopologicalSpace.induced (eval I M n) ⊥ := by
  rw [Ideal.adicModuleTopology_eq_iInf_induced]
  refine iInf_congr fun n ↦ TopologicalSpace.ext_nhds fun x ↦ ?_
  rw [TauCeti.nhds_induced_bot, TauCeti.nhds_induced_bot]
  congr 1
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Submodule.mkQ_apply,
    Submodule.Quotient.eq, pow_smul_top_eq_ker_eval fg, LinearMap.mem_ker, map_sub, sub_eq_zero]

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- For a finitely generated ideal, continuity into the completion with its adic module
topology is equivalent to local constancy of every reduction. -/
theorem continuous_adicModuleTopology_iff_forall_isLocallyConstant (fg : I.FG)
    {X : Type*} [TopologicalSpace X] {f : X → AdicCompletion I M} :
    @Continuous _ _ _ (I.adicModuleTopology _) f ↔
      ∀ n : ℕ, IsLocallyConstant (fun x ↦ eval I M n (f x)) := by
  rw [adicModuleTopology_eq_iInf_induced_eval M fg]
  simp only [continuous_iInf_rng, continuous_induced_rng, Function.comp_def]
  exact forall_congr' fun _ ↦
    (@IsLocallyConstant.iff_continuous _ _ _ ⊥ (discreteTopology_bot _) _).symm

/-- For a finitely generated ideal, the discrete reductions separate points of the
completion, so its adic module topology is Hausdorff. -/
theorem t2Space_adicModuleTopology (fg : I.FG) :
    @T2Space (AdicCompletion I M) (I.adicModuleTopology _) := by
  let := I.adicModuleTopology (AdicCompletion I M)
  let : ∀ n : ℕ, TopologicalSpace (M ⧸ I ^ n • (⊤ : Submodule R M)) := fun _ ↦ ⊥
  have : ∀ n : ℕ, DiscreteTopology (M ⧸ I ^ n • (⊤ : Submodule R M)) :=
    fun _ ↦ discreteTopology_bot _
  have h := (continuous_adicModuleTopology_iff_forall_isLocallyConstant
    (M := M) (f := id) fg).mp continuous_id
  exact T2Space.of_injective_continuous
    (f := fun x : AdicCompletion I M ↦ fun n ↦ eval I M n x)
    (fun _ _ he ↦ AdicCompletion.ext (congrFun he))
    (continuous_pi fun n ↦ (h n).continuous)

end AdicCompletion
