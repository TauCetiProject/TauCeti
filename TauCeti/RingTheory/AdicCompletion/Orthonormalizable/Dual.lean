/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import TauCeti.RingTheory.AdicCompletion.Orthonormalizable
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Pointwise duals of orthonormalizable modules

Over a complete adic ring, evaluation on a lifted residue basis identifies the pointwise dual
of an orthonormalizable module with a product of copies of the coefficient ring. In particular,
over a compact coefficient ring the dual is pro-free. The index type can be infinite. Each
evaluation is continuous in the product coordinates because, modulo any power of the ideal,
it depends on only finitely many coordinates. Evaluation also identifies the original module
with the continuous dual of its pointwise dual.

## References

* M. Emerton, *Local-global compatibility in the p-adic Langlands programme for GL₂/ℚ*,
  draft of 23 March 2011, Appendix B, Definition B.10 and Proposition B.11.
-/

public section

open Filter Module Submodule Topology

namespace Module.Dual

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

/-- The algebraic dual with the topology of pointwise convergence in the coefficient ring. -/
abbrev Pointwise :=
  WeakBilin (LinearMap.id : Module.Dual R V →ₗ[R] V →ₗ[R] R)

/-- Evaluation on a vector, as a linear functional on the pointwise dual. -/
noncomputable def pointwiseEval (x : V) : Pointwise R V →ₗ[R] R :=
  (WeakBilin.pairing LinearMap.id).flip x

@[simp]
theorem pointwiseEval_apply (x : V) (f : Pointwise R V) :
    pointwiseEval R V x f = (WeakBilin.linearEquiv LinearMap.id R f : Module.Dual R V) x := (rfl)

variable [TopologicalSpace R]

/-- Evaluation on a fixed vector is continuous for the pointwise topology. -/
@[fun_prop]
theorem continuous_pointwiseEval (x : V) : Continuous (pointwiseEval R V x) :=
  LinearMap.IsWeak.continuous_eval _ x

end Module.Dual

universe u v

variable {R : Type u} {V : Type v} {ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {I : Ideal R} [TauCeti.IsOrthonormalizable I V]

namespace Module.Basis

open TauCeti.IsOrthonormalizable

variable (b : Basis ι (R ⧸ I) (V ⧸ (I • ⊤ : Submodule R V))) (v : ι → V)
  (hv : ∀ i, Submodule.Quotient.mk (v i) = b i)

include hv in
private theorem exists_sub_linearCombination_mem_pow (x : V) (n : ℕ) :
    ∃ c : ι →₀ R, x - Finsupp.linearCombination R v c ∈ I ^ n • (⊤ : Submodule R V) := by
  have h := (AdicCompletion.map_bijective_iff.mp (bijective_map_linearCombination b v hv)).1
  obtain ⟨y, hy⟩ := AdicCompletion.reduceModIdeal_surjective_of_mkQ_comp_surjective h n
    (Submodule.Quotient.mk x)
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨c, Submodule.Quotient.eq _ |>.mp (by
    simpa only [LinearMap.reduceModIdeal_apply] using hy.symm)⟩

variable [IsAdicComplete I R]

/-- Values on a lifted residue basis freely determine a linear functional. -/
noncomputable def dualEquivPi :
    Module.Dual R V ≃ₗ[R] (ι → R) :=
  (LinearEquiv.ofBijective ((LinearMap.llcomp R (ι →₀ R) V R).flip (Finsupp.linearCombination R v))
    (AdicCompletion.bijective_comp_of_map_bijective (bijective_map_linearCombination b v hv))).trans
      ((Finsupp.basisSingleOne (R := R) (ι := ι)).constr R).symm

/-- Each coordinate is evaluation on the corresponding lifted basis vector. -/
@[simp]
theorem dualEquivPi_apply (f : Module.Dual R V) (i : ι) :
    dualEquivPi b v hv f i = f (v i) := by
  rw [dualEquivPi, LinearEquiv.trans_apply, Basis.constr_symm_apply, Finsupp.coe_basisSingleOne]
  -- The forward map of the linear equivalence is precomposition with `linearCombination`.
  change f (Finsupp.linearCombination R v (Finsupp.single i 1)) = f (v i)
  simp

variable [TopologicalSpace R]

/-- Evaluation on lifts of a residue basis identifies the pointwise dual with a product of
copies of the coefficient ring. -/
noncomputable def pointwiseDualEquivPi (hI : IsAdic I) :
    Module.Dual.Pointwise R V ≃L[R] (ι → R) := by
  let E := (WeakBilin.linearEquiv LinearMap.id R).trans (dualEquivPi b v hv)
  have eval (f : Module.Dual.Pointwise R V) (i : ι) :
      E f i = Module.Dual.pointwiseEval R V (v i) f := by
    simp only [E, LinearEquiv.trans_apply, dualEquivPi_apply, Module.Dual.pointwiseEval_apply]
  have hE : Continuous (E : Module.Dual.Pointwise R V → (ι → R)) :=
    continuous_pi fun i ↦ by
      simp only [eval]
      exact Module.Dual.continuous_pointwiseEval R V (v i)
  refine ⟨E, hE, ?_⟩
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  apply WeakBilin.continuous_of_continuous_eval
  intro x
  let L := (Module.Dual.pointwiseEval R V x).comp E.symm.toLinearMap
  apply continuous_of_continuousAt_zero L
  rw [ContinuousAt, map_zero]
  refine hI.hasBasis_nhds_zero.tendsto_right_iff.2 fun n _ ↦ ?_
  obtain ⟨c, hc⟩ := exists_sub_linearCombination_mem_pow b v hv x n
  have hsum : Continuous fun a : ι → R ↦ ∑ i ∈ c.support, c i * a i :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  have hs : ∀ᶠ a : ι → R in 𝓝 0, (∑ i ∈ c.support, c i * a i) ∈ I ^ n := by
    have ht := hsum.continuousAt (x := (0 : ι → R))
    simp only [ContinuousAt, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at ht
    exact ht.eventually (hI.hasBasis_nhds_zero.mem_iff.mpr ⟨n, trivial, Set.Subset.rfl⟩)
  filter_upwards [hs] with a ha
  let f : Module.Dual R V := WeakBilin.linearEquiv LinearMap.id R (E.symm a)
  have hf (i : ι) : f (v i) = a i :=
    (eval (E.symm a) i).symm.trans (congrFun (E.apply_symm_apply a) i)
  have hmem : f (x - Finsupp.linearCombination R v c) ∈ I ^ n • (⊤ : Submodule R R) :=
    smul_top_le_comap_smul_top (I ^ n) f hc
  have hvalue : f (Finsupp.linearCombination R v c) = ∑ i ∈ c.support, c i * a i := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, hf, smul_eq_mul]
  have hdiff : f x - ∑ i ∈ c.support, c i * a i ∈ I ^ n := by
    simpa only [map_sub, hvalue, smul_eq_mul, Ideal.mul_top] using hmem
  simpa only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Module.Dual.pointwiseEval_apply, SetLike.mem_coe, f] using (sub_mem_iff_left _ ha).mp hdiff

/-- The product coordinates of a functional are its values on the lifted basis. -/
@[simp]
theorem pointwiseDualEquivPi_apply (hI : IsAdic I)
    (f : Module.Dual.Pointwise R V) (i : ι) :
    pointwiseDualEquivPi b v hv hI f i = Module.Dual.pointwiseEval R V (v i) f := by
  simp only [pointwiseDualEquivPi, ContinuousLinearEquiv.coe_mk, LinearEquiv.trans_apply,
    dualEquivPi_apply, Module.Dual.pointwiseEval_apply]

end Module.Basis

namespace TauCeti.IsOrthonormalizable

variable [IsAdicComplete I R] [TopologicalSpace R]

/-- The pointwise dual of an orthonormalizable module is topologically a product of copies of
the coefficient ring. -/
theorem exists_pointwiseDual_equiv_pi (hI : IsAdic I) :
    ∃ κ : Type v, Nonempty (Module.Dual.Pointwise R V ≃L[R] (κ → R)) := by
  let basis := Module.Free.chooseBasis (R ⧸ I) (V ⧸ (I • ⊤ : Submodule R V))
  choose w hw using fun i ↦ Submodule.Quotient.mk_surjective _ (basis i)
  exact ⟨_, ⟨basis.pointwiseDualEquivPi w hw hI⟩⟩

/-- Over a compact adic coefficient ring, the pointwise dual is compact. -/
theorem compactSpace_pointwiseDual [CompactSpace R] (hI : IsAdic I) :
    CompactSpace (Module.Dual.Pointwise R V) := by
  obtain ⟨_, ⟨e⟩⟩ := exists_pointwiseDual_equiv_pi (V := V) hI
  exact e.symm.surjective.compactSpace e.symm.continuous

variable (b : Basis ι (R ⧸ I) (V ⧸ (I • ⊤ : Submodule R V))) (v : ι → V)
  (hv : ∀ i, Submodule.Quotient.mk (v i) = b i)

include hv in
private theorem eq_zero_of_pointwiseEval_eq_zero (hI : IsAdic I) {x : V}
    (hx : Module.Dual.pointwiseEval R V x = 0) : x = 0 := by
  classical
  let E := b.pointwiseDualEquivPi v hv hI
  refine (inferInstance : IsHausdorff I V).haus x fun n ↦ SModEq.zero.2 ?_
  obtain ⟨c, hc⟩ := b.exists_sub_linearCombination_mem_pow v hv x n
  apply (sub_mem_iff_left _ hc).mp
  rw [sub_sub_self, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hcoeff : c i ∈ I ^ n := by
    let f := E.symm (Pi.single i 1)
    have he (j : ι) :
        Module.Dual.pointwiseEval R V (v j) f = Pi.single (M := fun _ : ι ↦ R) i 1 j := by
      simpa only [E, Basis.pointwiseDualEquivPi_apply] using congrFun (E.apply_symm_apply _) j
    let φ : Module.Dual R V := WeakBilin.linearEquiv LinearMap.id R f
    have hφ (j : ι) : φ (v j) = Pi.single (M := fun _ : ι ↦ R) i 1 j :=
      (Module.Dual.pointwiseEval_apply R V (v j) f).symm.trans (he j)
    have hzero : φ x = 0 := by
      simpa only [Module.Dual.pointwiseEval_apply, LinearMap.zero_apply, φ] using
        DFunLike.congr_fun hx f
    have hlin : φ.comp (Finsupp.linearCombination R v) = Finsupp.lapply i := by
      apply Finsupp.lhom_ext
      intro j a
      by_cases h : i = j <;>
        simp [h, eq_comm, hφ]
    have hh : φ (x - Finsupp.linearCombination R v c) ∈ I ^ n • (⊤ : Submodule R R) :=
      smul_top_le_comap_smul_top (I ^ n) φ hc
    have hl : φ (Finsupp.linearCombination R v c) = c i := DFunLike.congr_fun hlin c
    simpa only [map_sub, hzero, hl,
      zero_sub, smul_eq_mul, Ideal.mul_top, neg_mem_iff] using hh
  exact smul_mem_smul hcoeff mem_top

include hv in
private theorem exists_eventually_sub_pointwiseEval_sum (hI : IsAdic I) [DecidableEq ι]
    (ℓ : Module.Dual.Pointwise R V →L[R] R) :
    ∃ x : V, ∀ n : ℕ, ∀ᶠ J : Finset ι in atTop,
      x - ∑ i ∈ J, ℓ ((b.pointwiseDualEquivPi v hv hI).symm (Pi.single i 1)) • v i ∈
        I ^ n • (⊤ : Submodule R V) := by
  let e := b.pointwiseDualEquivPi v hv hI
  let g := ℓ.comp e.symm.toContinuousLinearMap
  let a (i : ι) := g (Pi.single i 1)
  -- The basis vectors of the product tend to zero along the cofinite filter.
  have tendsto_single : Tendsto (fun i : ι ↦ Pi.single i (1 : R)) cofinite (𝓝 (0 : ι → R)) := by
    rw [tendsto_pi_nhds]
    intro j
    exact tendsto_const_nhds.congr' <| (eventually_cofinite_ne j).mono fun i hi ↦ by
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
  have ha : Tendsto a cofinite (𝓝 0) := by
    simpa only [a, Function.comp_def, map_zero] using (g.continuous.tendsto _).comp
      tendsto_single
  have hfin (n : ℕ) : {i | a i ∉ I ^ n}.Finite :=
    mem_cofinite.mp (ha.eventually (hI.hasBasis_nhds_zero.mem_iff.mpr
      ⟨n, trivial, Set.Subset.rfl⟩))
  -- Sums over sets containing the support modulo `I ^ n` agree modulo `I ^ n • ⊤`.
  let F (n : ℕ) := (hfin n).toFinset
  have hF (n : ℕ) (i : ι) : i ∉ F n ↔ a i ∈ I ^ n := by simp [F]
  let s (J : Finset ι) := ∑ i ∈ J, a i • v i
  have hsub (n : ℕ) {J K : Finset ι} (hJ : F n ⊆ J) (hJK : J ⊆ K) :
      s J - s K ∈ I ^ n • (⊤ : Submodule R V) := by
    dsimp only [s]
    rw [← Finset.sum_sdiff hJK, add_comm, sub_add_cancel_left]
    exact neg_mem <| sum_mem fun i hi ↦
      smul_mem_smul ((hF n i).mp (fun hiF ↦ (Finset.mem_sdiff.mp hi).2 (hJ hiF))) mem_top
  have hmono : Monotone F := by
    intro m n hmn i hi
    by_contra hn
    exact ((hF m i).mpr (Ideal.pow_le_pow_right hmn ((hF n i).mp hn))) hi
  obtain ⟨x, hx⟩ := IsPrecomplete.prec (I := I) (f := fun n ↦ s (F n)) inferInstance
    fun hmn ↦ SModEq.sub_mem.mpr (hsub _ (Finset.Subset.refl _) (hmono hmn))
  refine ⟨x, fun n ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (F n)] with J hJ
  have hxJ : x - s J ∈ I ^ n • (⊤ : Submodule R V) := by
    simpa only [sub_add_sub_cancel] using
      add_mem (SModEq.sub_mem.mp (hx n).symm) (hsub n (Finset.Subset.refl _) hJ)
  exact hxJ

include hv in
private theorem exists_pointwiseEval_eq (hI : IsAdic I)
    (ℓ : Module.Dual.Pointwise R V →L[R] R) :
    ∃ x : V, ∀ f, Module.Dual.pointwiseEval R V x f = ℓ f := by
  classical
  let e := b.pointwiseDualEquivPi v hv hI
  let g := ℓ.comp e.symm.toContinuousLinearMap
  let s (J : Finset ι) := ∑ i ∈ J, g (Pi.single i 1) • v i
  obtain ⟨x, hx⟩ := exists_eventually_sub_pointwiseEval_sum b v hv hI ℓ
  refine ⟨x, fun f ↦ ?_⟩
  let φ : Module.Dual R V := WeakBilin.linearEquiv LinearMap.id R f
  suffices h : φ x = ℓ f by
    simpa only [Module.Dual.pointwiseEval_apply, φ] using h
  apply (IsHausdorff.eq_iff_smodEq (I := I)).2
  intro n
  have ht : HasSum (fun i ↦ Pi.single i (e f i)) (e f) := by
    rw [HasSum, tendsto_pi_nhds]
    intro j
    simpa +contextual [HasSum, Finset.sum_apply, Pi.single_apply, eq_comm] using
      hasSum_ite_eq j (e f j)
  have hgt := ((g.continuous.tendsto _).comp ht).eventually
    ((hI.hasBasis_nhds (g (e f))).mem_iff.mpr ⟨n, trivial, Set.Subset.rfl⟩)
  obtain ⟨J, hxJ, hlim⟩ := ((hx n).and hgt).exists
  have hmem : φ (x - s J) ∈ I ^ n • (⊤ : Submodule R R) :=
    smul_top_le_comap_smul_top (I ^ n) φ hxJ
  have h₁ : φ x - φ (s J) ∈ I ^ n := by
    simpa only [map_sub, smul_eq_mul, Ideal.mul_top] using hmem
  have h₂ : φ (s J) - ℓ f ∈ I ^ n := by
    obtain ⟨r, hr, hEq⟩ := hlim
    have he (i : ι) : e f i = φ (v i) := by
      simp only [e, Basis.pointwiseDualEquivPi_apply, Module.Dual.pointwiseEval_apply, φ]
    have hsum : g (∑ i ∈ J, Pi.single i (e f i)) = φ (s J) := by
      simp only [map_sum, s, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsng : (Pi.single i (e f i) : ι → R) = e f i • Pi.single i 1 := by
        rw [← Pi.single_smul', smul_eq_mul, mul_one]
      rw [hsng, map_smul, smul_eq_mul, he, mul_comm]
    have hge : g (e f) = ℓ f := by simp [g]
    simp only [Function.comp_apply] at hEq
    rw [hsum, hge] at hEq
    rwa [← hEq, add_sub_cancel_left]
  exact SModEq.sub_mem.mpr (by
    simpa only [smul_eq_mul, Ideal.mul_top, sub_add_sub_cancel] using add_mem h₁ h₂)

variable [ContinuousAdd R] [ContinuousConstSMul R R]

/-- Every continuous functional on the pointwise dual is represented by a unique vector. -/
noncomputable def pointwiseBidualEquiv (hI : IsAdic I) :
    V ≃ₗ[R] (Module.Dual.Pointwise R V →L[R] R) := by
  let eval : V →ₗ[R] (Module.Dual.Pointwise R V →L[R] R) :=
    { toFun := fun x ↦ ⟨Module.Dual.pointwiseEval R V x,
        Module.Dual.continuous_pointwiseEval R V x⟩
      map_add' := fun x y ↦ by ext f; simp
      map_smul' := fun a x ↦ by ext f; simp }
  let basis := Module.Free.chooseBasis (R ⧸ I) (V ⧸ (I • ⊤ : Submodule R V))
  choose w hw using fun i ↦ Submodule.Quotient.mk_surjective _ (basis i)
  refine LinearEquiv.ofBijective eval ⟨?_, ?_⟩
  · intro x y h
    apply sub_eq_zero.mp
    apply eq_zero_of_pointwiseEval_eq_zero basis w hw hI
    ext f
    have hxy := congrArg (fun L : Module.Dual.Pointwise R V →L[R] R ↦ L f) h
    simpa [eval, sub_eq_zero] using hxy
  · intro ℓ
    obtain ⟨x, hx⟩ := exists_pointwiseEval_eq basis w hw hI ℓ
    exact ⟨x, ContinuousLinearMap.ext hx⟩

/-- The bidual equivalence pairs a vector with a functional by evaluation. -/
@[simp]
theorem pointwiseBidualEquiv_apply (hI : IsAdic I) (x : V) (f : Module.Dual.Pointwise R V) :
    pointwiseBidualEquiv hI x f = Module.Dual.pointwiseEval R V x f := (rfl)

end TauCeti.IsOrthonormalizable
