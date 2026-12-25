/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.ModuleTopology.Pair
public import TauCeti.RingTheory.Huber.StandardEtale.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import TauCeti.RingTheory.Huber.ModuleTopology.FiniteAlgebra
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.GaussValuation
import TauCeti.Topology.Algebra.Module.Finite

/-!
# Finite étale algebras have standard étale presentations

Let `(A, A⁺)` be a complete Hausdorff Tate pair with pseudouniformiser `ϖ`, and let `S` be a
finite étale `A`-algebra with its natural module topology. Then the pair `(S, S⁺)`, where `S⁺` is
the integral closure of `A⁺`, has a standard étale presentation over `(A, A⁺)`.

The proof takes a submersive presentation `S = A[T₁, …, T_N] / (f₁, …, f_N)`, rescales the
variables by a power of `ϖ` so that they land in `S⁺`, and rescales the equations so that their
coefficients lie in `A⁺`. The inverse of the presenting map comes from the algebraic presentation,
and it is continuous because `S` carries the module topology.

## Main results

* `TauCeti.Huber.StandardEtalePresentation.nonempty_of_finite_etale`: the existence theorem.

## References

* R. Huber, *Étale Cohomology of Rigid Analytic Varieties and Adic Spaces*, Vieweg (1996), §1.7.
-/

public section

open Filter Topology MvPolynomial

namespace TauCeti.Huber

namespace StandardEtalePresentation

variable {A : Type*} [CommRing A]

/-- Partial derivatives of restricted series extend the partial derivatives of polynomials. -/
private theorem pderiv_aeval_X [TopologicalSpace A] [NonarchimedeanRing A] {N : ℕ} (j : Fin N)
    (p : MvPolynomial (Fin N) A) :
    tateSeries.pderiv j (aeval (tateSeries.X N A) p) =
      aeval (tateSeries.X N A) (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, tateSeries.pderiv_mul, hp, Derivation.leibniz, map_add, smul_eq_mul,
      smul_eq_mul, map_mul, map_mul, aeval_X, pderiv_X]
    rcases eq_or_ne i j with rfl | h
    · simp [tateSeries.pderiv_X_self, mul_comm]
    · simp [tateSeries.pderiv_X_of_ne h, h, mul_comm]

/-- A polynomial with coefficients in `Aplus` is a restricted series over `Aplus`. -/
private theorem aeval_X_mem_tateSeriesPlus [TopologicalSpace A] [NonarchimedeanRing A] {N : ℕ}
    {Aplus : Subring A} {p : MvPolynomial (Fin N) A} (hp : ∀ d, p.coeff d ∈ Aplus) :
    aeval (tateSeries.X N A) p ∈ tateSeriesPlus N A Aplus := by
  rw [p.as_sum, map_sum]
  refine sum_mem fun d _ ↦ ?_
  rw [aeval_monomial]
  exact mul_mem (algebraMap_mem_tateSeriesPlus_iff.mpr (hp d))
    (prod_mem fun i _ ↦ pow_mem (tateSeries.X_mem_tateSeriesPlus Aplus i) _)

/-- Rescaling the variables by `b` and then by `a` with `b * a = 1` is the identity. -/
private theorem aeval_C_mul_X_comp {N : ℕ} {a b : A} (hab : b * a = 1) :
    (aeval fun i ↦ C a * X i : MvPolynomial (Fin N) A →ₐ[A] MvPolynomial (Fin N) A).comp
      (aeval fun i ↦ C b * X i) = AlgHom.id A _ := algHom_ext fun i ↦ by
  have h : (C b * C a : MvPolynomial (Fin N) A) = 1 := by rw [← map_mul, hab, map_one]
  rw [AlgHom.comp_apply, aeval_X, map_mul, aeval_C, aeval_X, algebraMap_eq, ← mul_assoc, h,
    one_mul, AlgHom.id_apply]

/-- The chain rule for rescaling all variables by `a`. -/
private theorem pderiv_aeval_C_mul_X {N : ℕ} (a : A) (j : Fin N) (p : MvPolynomial (Fin N) A) :
    pderiv j (aeval (fun i ↦ C a * X i : Fin N → MvPolynomial (Fin N) A) p) =
      C a * aeval (fun i ↦ C a * X i : Fin N → MvPolynomial (Fin N) A) (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C b => rw [aeval_C, algebraMap_eq, pderiv_C, map_zero, mul_zero]
  | add p r hp hr => rw [map_add, map_add, hp, hr, map_add, map_add, mul_add]
  | mul_X p l hp =>
    rw [map_mul (aeval _), aeval_X, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
      hp, pderiv_C]
    rcases eq_or_ne l j with rfl | h
    · rw [pderiv_X_self]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X, map_one]
      ring
    · rw [pderiv_X_of_ne h]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X, map_zero]
      ring

/-- If `π : A⟨T⟩ → S` maps `A⁺⟨T⟩` into `S⁺`, then `S⁺` is the integral closure of the image. -/
private theorem mem_finiteAlgebra_plus_iff [TopologicalSpace A] [IsTopologicalRing A]
    [IsHuberRing A] {N : ℕ} (Aplus : Pair A) (S : Type*) [CommRing S] [Algebra A S]
    [Module.Finite A S] [TopologicalSpace S] [IsModuleTopology A S] [IsTopologicalRing S]
    [IsHuberRing S] (π : tateSeries N A →ₐ[A] S)
    (hπ : ∀ f ∈ tateSeriesPlus N A Aplus.plus, π f ∈ (Aplus.finiteAlgebra S).plus) (c : S) :
    c ∈ (Aplus.finiteAlgebra S).plus ↔
      ((tateSeriesPlus N A Aplus.plus).map (π : tateSeries N A →+* S)).subtype.IsIntegralElem
        c := by
  let R := (tateSeriesPlus N A Aplus.plus).map (π : tateSeries N A →+* S)
  have hRW : R ≤ (Aplus.finiteAlgebra S).plus := by
    rintro _ ⟨f, hf, rfl⟩
    exact hπ f hf
  have hAR : Aplus.plus.map (algebraMap A S) ≤ R := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, algebraMap_mem_tateSeriesPlus_iff.mpr ha, π.commutes a⟩
  constructor
  · intro hc
    have hc' : IsIntegral (Aplus.plus.map (algebraMap A S)) c :=
      (Pair.mem_finiteAlgebra_plus Aplus S).mp hc
    obtain ⟨p, hp, hpc⟩ := hc'
    refine ⟨p.map (Subring.inclusion hAR), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpc
  · intro hc
    obtain ⟨p, hp, hpc⟩ := hc
    refine Subring.isIntegrallyClosedIn_iff.mp
      (Aplus.finiteAlgebra S).isRingOfIntegralElements.isIntegrallyClosedIn
      ⟨p.map (Subring.inclusion hRW), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpc

/-- An étale algebra has a square submersive presentation, with the variables indexed by the
relations. -/
private theorem exists_submersivePresentation_map_eq {S : Type*} [CommRing S] [Algebra A S]
    [Algebra.Etale A S] :
    ∃ (N : ℕ) (P : Algebra.SubmersivePresentation A S (Fin N) (Fin N)), ∀ i, P.map i = i := by
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 0 A S :=
    (Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero).mp inferInstance
  obtain ⟨ι, σ, _, _, P₀, hP₀⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.out (n := 0) (R := A) (S := S)
  have hcard : Nat.card ι = Nat.card σ := by
    have h₁ := Nat.card_le_card_of_injective P₀.map P₀.map_inj
    rw [Algebra.Presentation.dimension] at hP₀
    omega
  let f : Fin (Nat.card σ) ≃ σ := (Finite.equivFin σ).symm
  let e : σ ≃ ι := Equiv.ofBijective P₀.map
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨P₀.map_inj, hcard.symm⟩)
  exact ⟨Nat.card σ, P₀.reindex (f.trans e) f, fun i ↦ (f.trans e).symm_apply_apply i⟩

/-- Powers of a topologically nilpotent element move each element into a given open subring. -/
private theorem eventually_pow_mul_mem [TopologicalSpace A] [IsTopologicalRing A] {t : A}
    (ht : IsTopologicallyNilpotent t) {U : Subring A} (hU : IsOpen (U : Set A)) (a : A) :
    ∀ᶠ n in atTop, t ^ n * a ∈ U := by
  have h : Tendsto (fun n ↦ t ^ n * a) atTop (𝓝 0) := by
    simpa using ht.mul_const a
  exact h.eventually_mem (hU.mem_nhds U.zero_mem)

/-- A map through which a quotient map factors by a continuous injection is open. -/
private theorem isOpenMap_of_comp_eq_mk [TopologicalSpace A] [IsTopologicalRing A] {S : Type*}
    [TopologicalSpace S] {I : Ideal A} {π : A → S} {ψ : S → A ⧸ I} (hψ : Continuous ψ)
    (hψinj : Function.Injective ψ) (h : ∀ f, ψ (π f) = Ideal.Quotient.mk I f) :
    IsOpenMap π := fun U hU ↦ by
  have hU' : π '' U = ψ ⁻¹' (Ideal.Quotient.mk I '' U) := by
    ext s
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, hf, (h f).symm⟩
    · rintro ⟨f, hf, hs⟩
      exact ⟨f, hf, hψinj ((h f).trans hs)⟩
  rw [hU']
  exact ((QuotientRing.isOpenMap_coe I) U hU).preimage hψ

/-- **Finite étale algebras have standard étale presentations**: if `S` is a finite étale algebra
over the complete Hausdorff Tate ring `A`, carrying its natural module topology, then `(S, S⁺)`,
with `S⁺` the integral closure of `A⁺`, has a standard étale presentation over `(A, A⁺)`. -/
theorem nonempty_of_finite_etale [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] (Aplus : Pair A) {ϖ : A}
    (hϖ : IsPseudoUniformizer ϖ) (S : Type*) [CommRing S] [Algebra A S] [Module.Finite A S]
    [Algebra.Etale A S] [TopologicalSpace S] [IsModuleTopology A S] [IsTopologicalRing S]
    [IsHuberRing S] :
    Nonempty (StandardEtalePresentation Aplus ϖ (Aplus.finiteAlgebra S)) := by
  have _ : Module.FinitePresentation A S :=
    Module.FinitePresentation.of_finite_of_finitePresentation A S
  have _ : Module.Projective A S := Module.Flat.projective_of_finitePresentation
  have _ : T2Space S := by
    have h := t2Space_moduleTopology_of_projective (A := A) (M := S)
    rwa [← eq_moduleTopology A S] at h
  have _ : FirstCountableTopology A :=
    have : (uniformity A).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
    inferInstance
  let _ : UniformSpace S := IsTopologicalAddGroup.rightUniformSpace S
  have _ : IsUniformAddGroup S := isUniformAddGroup_of_addCommGroup
  have _ : CompleteSpace S := completeSpace_of_isModuleTopology (A := A)
  let W := Aplus.finiteAlgebra S
  obtain ⟨N, P, hmap⟩ := exists_submersivePresentation_map_eq (A := A) (S := S)
  -- Rescale the variables so that their images lie in `S⁺`.
  have hϖS : IsTopologicallyNilpotent (algebraMap A S ϖ) :=
    hϖ.isTopologicallyNilpotent.map (_root_.continuous_algebraMap A S)
  have hS := eventually_pow_mul_mem hϖS W.isRingOfIntegralElements.isOpen
  obtain ⟨m, hm⟩ := (eventually_all.mpr fun i ↦ hS (P.val i)).exists
  let v : Aˣ := hϖ.isUnit.unit ^ m
  have hv : (v : A) = ϖ ^ m := by simp [v]
  let y : Fin N → S := fun i ↦ algebraMap A S ϖ ^ m * P.val i
  let θ : MvPolynomial (Fin N) A →ₐ[A] MvPolynomial (Fin N) A :=
    aeval fun i ↦ C (↑v⁻¹ : A) * X i
  let θ' : MvPolynomial (Fin N) A →ₐ[A] MvPolynomial (Fin N) A :=
    aeval fun i ↦ C (v : A) * X i
  have hθθ' : θ.comp θ' = AlgHom.id A _ := aeval_C_mul_X_comp v.mul_inv
  have hyθ : (aeval y).comp θ = aeval P.val := algHom_ext fun i ↦ by
    simp [θ, y, ← map_pow, ← hv, ← Algebra.smul_def, smul_smul]
  have hyθ' : (aeval P.val).comp θ' = aeval y := algHom_ext fun i ↦ by
    simp [θ', y, hv, map_pow]
  -- Rescale the equations so that their coefficients lie in `A⁺`.
  have hA := eventually_pow_mul_mem hϖ.isTopologicallyNilpotent
    Aplus.isRingOfIntegralElements.isOpen
  obtain ⟨M, hM⟩ := (eventually_all.mpr fun j : Fin N ↦
    (θ (P.relation j)).support.eventually_all.mpr fun d _ ↦
      hA ((θ (P.relation j)).coeff d)).exists
  let G : Fin N → MvPolynomial (Fin N) A := fun j ↦ C (ϖ ^ M) * θ (P.relation j)
  have hGplus : ∀ j d, (G j).coeff d ∈ Aplus.plus := fun j d ↦ by
    rw [coeff_C_mul]
    by_cases hd : d ∈ (θ (P.relation j)).support
    · exact hM j d hd
    · rw [notMem_support_iff.mp hd, mul_zero]
      exact Aplus.plus.zero_mem
  have hrel : ∀ j, aeval P.val (P.relation j) = 0 := P.aeval_val_relation
  have hyG : ∀ j, aeval y (G j) = 0 := fun j ↦ by
    rw [map_mul, ← AlgHom.comp_apply, hyθ, hrel, mul_zero]
  have hysurj : Function.Surjective (aeval y : MvPolynomial (Fin N) A →ₐ[A] S) := fun s ↦ by
    obtain ⟨p, hp⟩ : ∃ p, aeval P.val p = s := ⟨P.σ s, P.aeval_val_σ s⟩
    exact ⟨θ p, by rw [← AlgHom.comp_apply, hyθ, hp]⟩
  -- The presenting map and the closed ideal of equations.
  let q : Fin N → W.plus := fun i ↦ ⟨y i, hm i⟩
  let z := tateSeriesPair.evalHom (Pair.finiteAlgebra.algebraHom Aplus S) q
  let π₀ := z.toRingHom
  have hπ₀ : Continuous π₀ := z.continuous_toRingHom
  have hC : ∀ a, π₀ (algebraMap A (tateSeries N A) a) = algebraMap A S a := fun a ↦ by
    simp [π₀, z, tateSeriesPair.toRingHom_evalHom, algebraMap_weightedRestrictedSubring,
      coe_weightedC, Pair.finiteAlgebra.algebraHom_toRingHom]
  let π : tateSeries N A →ₐ[A] S := { π₀ with commutes' := hC }
  have hX : ∀ i, π (tateSeries.X N A i) = y i := fun i ↦ by
    change π₀ _ = _
    simp [π₀, z, q, tateSeriesPair.toRingHom_evalHom, tateSeries.X_eq_weightedX, coe_weightedX]
  let ι' : MvPolynomial (Fin N) A →ₐ[A] tateSeries N A := aeval (tateSeries.X N A)
  have hπι : π.comp ι' = aeval y := algHom_ext fun i ↦ by simp [ι', hX]
  have hπι' : ∀ p, π (ι' p) = aeval y p := fun p ↦ AlgHom.congr_fun hπι p
  let F : Fin N → tateSeries N A := fun j ↦ ι' (G j)
  let I : Ideal (tateSeries N A) := (Ideal.span (Set.range F)).closure
  have hIclosed : IsClosed (I : Set (tateSeries N A)) := by
    change IsClosed ((Ideal.span (Set.range F)).closure : Set (tateSeries N A))
    rw [Ideal.coe_closure]
    exact isClosed_closure
  have hFI : ∀ j, F j ∈ I := fun j ↦ subset_closure (Ideal.subset_span ⟨j, rfl⟩)
  have hIπ : I ≤ RingHom.ker π₀ :=
    Ideal.closure_le_ker_of_continuous hπ₀ (Ideal.span_le.mpr
      (Set.range_subset_iff.mpr fun j ↦ RingHom.mem_ker.mpr ((hπι' (G j)).trans (hyG j))))
  -- The inverse map `S → A⟨T⟩ / I`, from the algebraic presentation.
  let mk : tateSeries N A →ₐ[A] tateSeries N A ⧸ I := Ideal.Quotient.mkₐ A I
  have hker : RingHom.ker (aeval y : MvPolynomial (Fin N) A →ₐ[A] S).toRingHom ≤
      RingHom.ker (mk.comp ι').toRingHom := fun p hp ↦ by
    have hp' : aeval y p = 0 := RingHom.mem_ker.mp hp
    have h0 : θ' p ∈ Ideal.span (Set.range P.relation) := by
      rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val, RingHom.mem_ker]
      exact (AlgHom.congr_fun hyθ' p).trans hp'
    have h1 : Ideal.span (Set.range P.relation) ≤
        RingHom.ker ((mk.comp ι').comp θ).toRingHom := by
      refine Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ RingHom.mem_ker.mpr ?_)
      have h : mk (ι' (C (ϖ ^ M) * θ (P.relation j))) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (hFI j)
      rw [map_mul, map_mul, ← algebraMap_eq, AlgHom.commutes, AlgHom.commutes] at h
      exact ((hϖ.isUnit.pow M).map (algebraMap A (tateSeries N A ⧸ I))).mul_right_eq_zero.mp h
    have h2 : mk (ι' (θ (θ' p))) = 0 := RingHom.mem_ker.mp (h1 h0)
    have h3 : θ (θ' p) = p := AlgHom.congr_fun hθθ' p
    rw [h3] at h2
    exact RingHom.mem_ker.mpr h2
  let ψ : S →ₐ[A] tateSeries N A ⧸ I :=
    AlgHom.liftOfSurjective (aeval y) hysurj (mk.comp ι') hker
  have hψy : ∀ p, ψ (aeval y p) = mk (ι' p) := fun p ↦
    AlgHom.liftOfSurjective_apply _ hysurj _ hker p
  have hmk : Continuous (Ideal.Quotient.mk I) := (QuotientRing.isOpenQuotientMap_mk I).continuous
  have hAT : Continuous (algebraMap A (tateSeries N A)) := by
    rw [algebraMap_weightedRestrictedSubring]
    exact continuous_weightedC isWeightFamily_one_weight
  have hψ : Continuous ψ := IsModuleTopology.continuous_of_ringHom (R := A) ψ.toRingHom
    ((hmk.comp hAT).congr fun a ↦ (ψ.commutes a).symm)
  have hψπ : ψ.toRingHom.comp π₀ = Ideal.Quotient.mk I := by
    refine weightedRestrictedSubring_ringHom_ext_of_continuous isWeightFamily_one_weight
      (hψ.comp hπ₀) hmk (fun a ↦ ?_) fun i ↦ ?_
    · rw [← algebraMap_weightedRestrictedSubring]
      exact (congrArg ψ (hC a)).trans (ψ.commutes a)
    · rw [← tateSeries.X_eq_weightedX]
      change ψ (π (tateSeries.X N A i)) = mk (tateSeries.X N A i)
      have h := hψy (MvPolynomial.X i)
      rw [aeval_X, ← hX] at h
      exact h.trans (congrArg mk (aeval_X _ _))
  have hψπ' : ∀ f, ψ (π f) = mk f := fun f ↦ RingHom.congr_fun hψπ f
  have hψinj : Function.Injective ψ := by
    refine Function.LeftInverse.injective (g := Ideal.Quotient.lift I π₀ fun x hx ↦ hIπ hx)
      fun s ↦ ?_
    obtain ⟨p, rfl⟩ := hysurj s
    rw [hψy]
    exact hπι' p
  have hkerπ : RingHom.ker (π : tateSeries N A →+* S) = I := by
    refine le_antisymm (fun f hf ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_) fun _ hf ↦ hIπ hf
    change mk f = 0
    rw [← hψπ', show π f = 0 from RingHom.mem_ker.mp hf, map_zero]
  have hπsurj : Function.Surjective π := fun s ↦ by
    obtain ⟨p, rfl⟩ := hysurj s
    exact ⟨ι' p, hπι' p⟩
  have hπopen : IsOpenMap π := isOpenMap_of_comp_eq_mk hψ hψinj hψπ'
  -- The Jacobian is a unit of `S`.
  have hjac : IsUnit (π (tateSeries.jacobian F)) := by
    let c : S := algebraMap A S (ϖ ^ M) * algebraMap A S (↑v⁻¹ : A)
    have hd : ∀ j p, pderiv j (θ p) = C (↑v⁻¹ : A) * θ (pderiv j p) :=
      pderiv_aeval_C_mul_X (↑v⁻¹ : A)
    have hentry : ∀ i j, π (tateSeries.pderiv j (F i)) =
        c * algebraMap P.Ring S (P.jacobiMatrix j i) := fun i j ↦ by
      have h₁ : tateSeries.pderiv j (F i) = ι' (pderiv j (G i)) := pderiv_aeval_X j (G i)
      have h₂ : pderiv j (G i) = C (ϖ ^ M) * (C (↑v⁻¹ : A) * θ (pderiv j (P.relation i))) := by
        change pderiv j (C (ϖ ^ M) * θ (P.relation i)) = _
        rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, hd, smul_eq_mul]
      have h₃ : aeval y (θ (pderiv j (P.relation i))) =
          algebraMap P.Ring S (P.jacobiMatrix j i) :=
        (AlgHom.congr_fun hyθ _).trans ((P.algebraMap_apply _).trans
          (by rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply, hmap])).symm
      rw [h₁, hπι', h₂, map_mul, map_mul, aeval_C, aeval_C, h₃]
      exact (mul_assoc _ _ _).symm
    have hmat : (π : tateSeries N A →+* S).mapMatrix (tateSeries.jacobianMatrix F) =
        c • (P.jacobiMatrix.map (algebraMap P.Ring S)).transpose :=
      Matrix.ext fun i j ↦
        (congrArg π (tateSeries.jacobianMatrix_apply F i j)).trans (hentry i j)
    have hdet : π (tateSeries.jacobian F) = c ^ N * P.jacobian := by
      have h : π (tateSeries.jacobianMatrix F).det =
          ((π : tateSeries N A →+* S).mapMatrix (tateSeries.jacobianMatrix F)).det :=
        RingHom.map_det (π : tateSeries N A →+* S) _
      rw [tateSeries.jacobian_def, h, hmat, Matrix.det_smul, Matrix.det_transpose,
        Fintype.card_fin, Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
        RingHom.map_det, RingHom.mapMatrix_apply]
    rw [hdet]
    exact ((((hϖ.isUnit.pow M).map (algebraMap A S)).mul
      (v⁻¹.isUnit.map (algebraMap A S))).pow N).mul P.jacobian_isUnit
  obtain ⟨u, hu⟩ := hjac
  obtain ⟨k, hk⟩ := (hS ↑u⁻¹).exists
  -- The plus ring is the integral closure of `π (A⁺⟨T⟩)`.
  have hplus := mem_finiteAlgebra_plus_iff Aplus S π fun f hf ↦
    z.map_mem_plus f (by rwa [Pair.weighted_plus_one_weight Aplus])
  exact ⟨{
    isPseudoUniformizer := hϖ
    N := N
    F := F
    F_mem_plus := fun j ↦ aeval_X_mem_tateSeriesPlus (hGplus j)
    k := k
    π := π
    isQuotientMap_π := hπopen.isQuotientMap hπ₀ hπsurj
    ker_π := hkerπ
    mem_plus_iff := hplus
    exists_unit_π_jacobian := ⟨u, hu, by rw [map_pow]; exact hk⟩ }⟩

end StandardEtalePresentation

end TauCeti.Huber
