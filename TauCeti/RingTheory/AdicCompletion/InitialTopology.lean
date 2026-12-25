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

* `AdicCompletion.isClosedEmbedding_eval`: with this topology `AdicCompletion I M` is a closed
  subspace of the product of the discrete quotients `M ⧸ I ^ n • ⊤`.

* `AdicCompletion.isCompact_setOf_forall_eval_mem`,
  `AdicCompletion.isCompact_setOf_forall_evalₐ_mem`: prescribing finitely many values in each of
  these quotients cuts out a compact subset. The quotients themselves may be infinite.

* `AdicCompletion.evalOneₐ_eq_zero_iff_forall`: the kernel of the projection onto `R ⧸ I` is the
  inverse limit of the ideals `I / I ^ n`.

* `AdicCompletion.ker_evalOneₐ`: for a finitely generated ideal, `I · AdicCompletion I R` is the
  kernel of the projection onto `R ⧸ I`.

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

/-- The adic module topology on the completion is Hausdorff for every ideal. -/
theorem t2Space_adicModuleTopology :
    @T2Space (AdicCompletion I M) (I.adicModuleTopology _) := by
  let := I.adicTopology
  let := I.adicModuleTopology (AdicCompletion I M)
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx ↦ ?_
  by_contra! h
  exact hx <| IsHausdorff.haus' (I := I) x fun n ↦ SModEq.zero.mpr <|
    h _ ((I.hasBasis_nhds_zero_adicModule (M := AdicCompletion I M)).mem_of_mem (i := n) trivial)

/-! ### Compactness -/

/-- For a finitely generated ideal, the evaluations embed the completion as a closed subspace of
the product of the discrete quotients `M ⧸ I ^ n • ⊤`: the compatible families. -/
theorem isClosedEmbedding_eval (fg : I.FG) :
    letI := I.adicModuleTopology (AdicCompletion I M)
    letI (n : ℕ) : TopologicalSpace (M ⧸ (I ^ n • ⊤ : Submodule R M)) := ⊥
    Topology.IsClosedEmbedding fun (x : AdicCompletion I M) (n : ℕ) ↦ eval I M n x := by
  let := I.adicModuleTopology (AdicCompletion I M)
  let (n : ℕ) : TopologicalSpace (M ⧸ (I ^ n • ⊤ : Submodule R M)) := ⊥
  have (n : ℕ) : DiscreteTopology (M ⧸ (I ^ n • ⊤ : Submodule R M)) := ⟨rfl⟩
  refine ⟨⟨⟨?_⟩, fun x y h ↦ ext fun n ↦ congrFun h n⟩, ?_⟩
  · rw [adicModuleTopology_eq_iInf_induced_eval M fg, Pi.topologicalSpace, induced_iInf]
    simp only [induced_compose, Function.comp_def]
  · have : Set.range (fun (x : AdicCompletion I M) (n : ℕ) ↦ eval I M n x) =
        ⋂ (m : ℕ) (n : ℕ) (h : m ≤ n), {f | transitionMap I M h (f n) = f m} := by
      ext f
      simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨by rintro ⟨x, rfl⟩ m n h; exact x.property h,
        fun h ↦ ⟨⟨f, fun {m n} hmn ↦ h m n hmn⟩, rfl⟩⟩
    rw [this]
    exact isClosed_iInter fun m ↦ isClosed_iInter fun n ↦ isClosed_iInter fun h ↦
      isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply n)) (continuous_apply m)

/-- For a finitely generated ideal, prescribing a finite set of values for every reduction cuts out
a compact subset of the completion. -/
theorem isCompact_setOf_forall_eval_mem (fg : I.FG)
    {K : ∀ n : ℕ, Set (M ⧸ (I ^ n • ⊤ : Submodule R M))} (hK : ∀ n, (K n).Finite) :
    @IsCompact _ (I.adicModuleTopology _) {x : AdicCompletion I M | ∀ n, eval I M n x ∈ K n} := by
  let := I.adicModuleTopology (AdicCompletion I M)
  let (n : ℕ) : TopologicalSpace (M ⧸ (I ^ n • ⊤ : Submodule R M)) := ⊥
  convert (isClosedEmbedding_eval (M := M) fg).isCompact_preimage
    (isCompact_univ_pi fun n ↦ (hK n).isCompact) using 1
  ext x
  simp

/-- For a finitely generated ideal `I`, the kernel of the projection of the completion onto `R ⧸ I`
is the extended ideal `I · AdicCompletion I R`. -/
theorem ker_evalOneₐ (fg : I.FG) :
    RingHom.ker (evalOneₐ I : AdicCompletion I R →+* R ⧸ I) =
      I.map (algebraMap R (AdicCompletion I R)) := by
  have h := ker_evalₐ_eq_map_pow fg 1
  simp only [pow_one (I.map _), Ideal.map_pow] at h
  rw [← h]
  ext x
  rw [RingHom.mem_ker, RingHom.mem_ker, RingHom.coe_coe, RingHom.coe_coe, ← factorₐ_evalₐ_one]
  exact map_eq_zero_iff _ (Ideal.quotEquivOfEq (pow_one I)).injective

/-- **The kernel of the projection onto `R ⧸ I` is the inverse limit of the `I / I ^ n`**: an
element of the completion vanishes modulo `I` if and only if each of its reductions lies in the
ideal `I / I ^ n` of `R ⧸ I ^ n`. -/
theorem evalOneₐ_eq_zero_iff_forall {x : AdicCompletion I R} :
    evalOneₐ I x = 0 ↔ ∀ n, evalₐ I n x ∈ I.map (Ideal.Quotient.mk (I ^ n)) := by
  refine ⟨fun hx n ↦ ?_, fun h ↦ ?_⟩
  · obtain rfl | hn := n.eq_zero_or_pos
    · have : Subsingleton (R ⧸ I ^ 0) := Ideal.Quotient.subsingleton_iff.2 (by simp)
      exact Subsingleton.elim 0 (evalₐ I 0 x) ▸ zero_mem _
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
    have hr₁ := evalOneₐ_eq_mk_of_evalₐ_one (evalₐ_eq_mk_of_le hn hr.symm)
    rw [← hr]
    exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.1 (hr₁.symm.trans hx))
  · have h₁ : I.map (Ideal.Quotient.mk (I ^ 1)) = ⊥ := by
      rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker, pow_one]
    have h₂ : evalₐ I 1 x = 0 := by simpa [h₁] using h 1
    rw [← factorₐ_evalₐ_one, h₂, _root_.map_zero]

/-- For a finitely generated ideal `I` of `R`, prescribing a finite set of values in every quotient
`R ⧸ I ^ n` cuts out a compact subset of `AdicCompletion I R` for its adic topology. The quotients
themselves may be infinite, in which case `AdicCompletion I R` is not compact. -/
theorem isCompact_setOf_forall_evalₐ_mem (fg : I.FG) {K : ∀ n : ℕ, Set (R ⧸ I ^ n)}
    (hK : ∀ n, (K n).Finite) :
    @IsCompact _ (I.map (algebraMap R (AdicCompletion I R))).adicTopology
      {x : AdicCompletion I R | ∀ n, evalₐ I n x ∈ K n} := by
  rw [Ideal.adicTopology_map_algebraMap]
  have e (n : ℕ) : (I ^ n • ⊤ : Ideal R) = I ^ n := by simp
  convert isCompact_setOf_forall_eval_mem (M := R) fg
    (K := fun n ↦ Ideal.quotEquivOfEq (e n) ⁻¹' K n)
    fun n ↦ (hK n).preimage (RingEquiv.injective _).injOn using 1
  ext x
  refine forall_congr' fun n ↦ ?_
  rw [Set.mem_preimage, ← factor_eval_eq_evalₐ I x (e n).le]
  -- `Ideal.quotEquivOfEq` is the factor map.
  rfl

end AdicCompletion
