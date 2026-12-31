/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.Free
public import TauCeti.LinearAlgebra.Basis.QuotSMulTop
public import TauCeti.RingTheory.AdicCompletion.Regular.Reduction
import TauCeti.LinearAlgebra.Basis.ExtendedIdeal
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite

/-!
# Lifting a basis modulo a regular element

Suppose that multiplication by `r` is injective on `M` and put `I = (r)`. Choose lifts `v` in
`M` of a basis of `M / IM`. The same family gives a basis modulo every power of `I`
(`Module.Basis.liftQuotientPow`). When the index set is finite it gives a basis of the
completion over the completed ring (`Module.Basis.liftAdicCompletion`). The coordinates agree
under evaluation at every level.

The inclusion of the span of the lifts induces an isomorphism on completions. If the
coefficient ring is separated, these lifts are linearly independent and their span meets
the kernel of completion trivially.

These basis-lifting results require neither finiteness nor separatedness of `M`. For example,
a divisible summand can disappear completely on reduction. The comparison uses
`IsSMulRegular.bijective_quotSMulTop_map_pow` and `IsSMulRegular.bijective_adicCompletion_map`
on the map from a free module given by the lifts.

If the ring is `(r)`-adically separated and `r` lies in its Jacobson radical, Nakayama’s lemma
shows that a finitely generated `M` on which `r` acts injectively is free if and only if
`M / IM` is free over `R / I` (`Module.free_quotSMulTop_iff_free_of_isHausdorff`). Unlike
`Module.free_quotSMulTop_iff_free`, this criterion does not require finite presentation. It applies
to a finite extension `R → S` of local rings if the maximal ideal of `R` is principal and that of
`S` contains a nonzerodivisor (`TauCeti.Module.free_of_maximalIdeal_eq_span_singleton`).

## References

* C. Weibel, *The K-book*, proof of Proposition VI.7.3 and Warning VI.7.5.
-/

public section

open Function Submodule AdicCompletion

namespace Module.Basis

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] {I : Ideal R} {r : R}
  (b : Module.Basis ι (R ⧸ I) (M ⧸ (I • ⊤ : Submodule R M)))
  (v : ι → M) (hv : ∀ i, Submodule.Quotient.mk (v i) = b i)
  (hI : I = Ideal.span {r}) (hr : IsSMulRegular M r)

include hI hr in
/-- A map taking generators to lifts of a basis modulo an `M`-regular element induces an
isomorphism on completions. -/
theorem bijective_adicCompletion_map_of_lift {N : Type*} [AddCommGroup N] [Module R N]
    {c : ι → N} (hc : span R (Set.range c) = ⊤) {f : N →ₗ[R] M}
    (hf : ∀ i, Submodule.Quotient.mk (f (c i)) = b i) :
    Bijective (AdicCompletion.map I f) := by
  rw [hI]
  apply hr.bijective_adicCompletion_map
  rw [QuotSMulTop.map_bijective_iff_mapQSMulTop, ← hI]
  exact b.bijective_mapQSMulTop_of_lift hc hf

include hv hI hr in
/-- The inclusion of the span of the lifts induces an isomorphism on completions, even for
an infinite residue basis. -/
theorem bijective_adicCompletion_map_span :
    Bijective (AdicCompletion.map I (span R (Set.range v)).subtype) := by
  have hmem : ∀ i, v i ∈ span R (Set.range v) := fun i ↦ subset_span (Set.mem_range_self i)
  exact b.bijective_adicCompletion_map_of_lift hI hr
    ((span_range_subtype_eq_top_iff _ hmem).mpr rfl) hv

section

variable [IsHausdorff I R]
include hv hI hr

/-- Over a separated ring the chosen lifts are linearly independent in the original module. -/
theorem linearIndependent_lift : LinearIndependent R v := by
  have : IsHausdorff (Ideal.span {r}) (ι →₀ R) := hI ▸ IsHausdorff.of_free I _
  exact linearIndependent_iff_injective_finsuppLinearCombination.mpr
    (hr.injective_of_injective_quotSMulTop_map
      (b.bijective_quotSMulTop_map_linearCombination v hv hI).injective)

/-- Over a separated ring the span of the lifts meets the kernel of completion trivially. -/
theorem disjoint_span_ker_adicCompletionOf :
    Disjoint (span R (Set.range v)) (LinearMap.ker (of I M)) := by
  have : IsHausdorff (Ideal.span {r}) (ι →₀ R) := hI ▸ IsHausdorff.of_free I _
  rw [disjoint_iff, hI, ker_of_span_singleton, ← Finsupp.range_linearCombination]
  exact hr.range_inf_iInf_pow_smul_top_eq_bot
    (b.bijective_quotSMulTop_map_linearCombination v hv hI).injective

end

/-- Any lifts of a basis modulo an `M`-regular element give a basis modulo every power. -/
noncomputable def liftQuotientPow (n : ℕ) :
    Module.Basis ι (R ⧸ I ^ n) (M ⧸ (I ^ n • ⊤ : Submodule R M)) := by
  let c := Finsupp.basisSingleOne (R := R) (ι := ι)
  have hf : Bijective ((I ^ n).mapQSMulTop (Finsupp.linearCombination R v)) := by
    rw [hI, Ideal.span_singleton_pow, ← QuotSMulTop.map_bijective_iff_mapQSMulTop]
    exact hr.bijective_quotSMulTop_map_pow (b.bijective_quotSMulTop_map_linearCombination v hv hI) n
  exact (Module.Basis.mk (c.linearIndependent_mk_smul_top (I ^ n))
    (c.span_mk_smul_top (I ^ n)).ge).map (LinearEquiv.ofBijective _ hf)

/-- The lifted basis at level `n` consists of the classes of the chosen lifts. -/
@[simp]
theorem liftQuotientPow_apply (n : ℕ) (i : ι) :
    b.liftQuotientPow v hv hI hr n i = Submodule.Quotient.mk (v i) := by
  simp [liftQuotientPow]

variable [Finite ι]

/-- A finite basis modulo an `M`-regular element lifts to a basis of the completion over the
completed ring. The lifts need not generate `M` itself. -/
noncomputable def liftAdicCompletion :
    Module.Basis ι (AdicCompletion I R) (AdicCompletion I M) := by
  classical
  letI := Fintype.ofFinite ι
  have hf : Bijective (AdicCompletion.map I (Fintype.linearCombination R v)) :=
    b.bijective_adicCompletion_map_of_lift hI hr (Pi.basisFun R ι).span_eq
      (fun i ↦ by simp [Fintype.linearCombination_apply_single, hv])
  exact (Pi.basisFun (AdicCompletion I R) ι).map
    ((piEquivOfFintype I (fun _ : ι ↦ R)).symm.trans (LinearEquiv.ofBijective _ hf))

/-- The completed basis consists of the images of the chosen lifts. -/
@[simp]
theorem liftAdicCompletion_apply (i : ι) :
    b.liftAdicCompletion v hv hI hr i = of I M (v i) := by
  classical
  let := Fintype.ofFinite ι
  -- The completion action and multiplication on the completed ring give different instances
  -- on the product, so apply the basis and standard vector formulas explicitly.
  unfold liftAdicCompletion
  refine (Module.Basis.map_apply _ _ _).trans ?_
  rw [Pi.basisFun_apply]
  refine (congrArg (AdicCompletion.map I (Fintype.linearCombination R v))
    (piEquivOfFintype_symm_single I i)).trans ?_
  simp [map_of, Fintype.linearCombination_apply_single]

/-- Coordinates on the completion reduce to the coordinates in the lifted basis at level `n`. -/
@[simp]
theorem evalₐ_liftAdicCompletion_repr (n : ℕ) (x : AdicCompletion I M) (i : ι) :
    evalₐ I n ((b.liftAdicCompletion v hv hI hr).repr x i) =
      (b.liftQuotientPow v hv hI hr n).repr (eval I M n x) i := by
  let := Fintype.ofFinite ι
  let c := b.liftAdicCompletion v hv hI hr
  let d := b.liftQuotientPow v hv hI hr n
  have he : ∑ j, evalₐ I n (c.repr x j) • d j = eval I M n x := by
    conv_rhs => rw [← c.sum_repr x]
    simp only [AdicCompletion.eval_apply, val_sum_apply, smul_eval, val_smul_eq_evalₐ_smul,
      c, d, liftAdicCompletion_apply, liftQuotientPow_apply, of_apply, mkQ_apply]
  rw [← he]
  exact (congrFun (d.repr_sum_self (fun j ↦ evalₐ I n (c.repr x j))) i).symm

end Module.Basis

/-- Over a ring separated for the `(r)`-adic topology, freeness of a finite module can be
tested modulo an element `r` of the Jacobson radical acting injectively on the module.
Unlike `Module.free_quotSMulTop_iff_free`, this does not require finite presentation. -/
theorem Module.free_quotSMulTop_iff_free_of_isHausdorff (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {r : R}
    [IsHausdorff (Ideal.span {r}) R] (hr : r ∈ Ring.jacobson R) (reg : IsSMulRegular M r) :
    Module.Free (R ⧸ Ideal.span {r}) (QuotSMulTop r M) ↔ Module.Free R M := by
  refine ⟨fun free ↦ ?_, fun free ↦ inferInstance⟩
  let I := Ideal.span {r}
  let b := (Module.Free.chooseBasis (R ⧸ I) (QuotSMulTop r M)).map
    (QuotSMulTop.quotSpanSingletonSMulTopEquiv r M).symm
  choose v hv using fun i ↦ Submodule.Quotient.mk_surjective _ (b i)
  refine Module.Free.of_basis (Module.Basis.mk (b.linearIndependent_lift v hv rfl reg) ?_)
  apply Submodule.le_of_map_mkQ_le_map_mkQ_of_le_jacobson Module.Finite.fg_top
    ((Ideal.span_singleton_le_iff_mem _).mpr hr)
  have hcomp : (I • (⊤ : Submodule R M)).mkQ ∘ v = b := funext hv
  rw [Submodule.map_mkQ_span_eq_restrictScalars_span, ← Set.range_comp, hcomp, b.span_eq]
  exact le_top

/-- Let `S` be a finite local algebra over a local ring `R` whose maximal ideal is generated by `r`.
If `R` is `r`-adically separated and the maximal ideal of `S` contains a nonzerodivisor `s`, then
`S` is free over `R`. No domain or Noetherian instances are required as inputs: the other hypotheses
imply that `R` is a discrete valuation ring. -/
theorem TauCeti.Module.free_of_maximalIdeal_eq_span_singleton {R S : Type*} [CommRing R]
    [IsLocalRing R] [CommRing S] [IsLocalRing S] [Algebra R S] [Module.Finite R S] {r : R} {s : S}
    [IsHausdorff (Ideal.span {r}) R] (hr : IsLocalRing.maximalIdeal R = Ideal.span {r})
    (hs : s ∈ IsLocalRing.maximalIdeal S) (hs₀ : s ∈ nonZeroDivisors S) :
    Module.Free R S := by
  -- The element `r` divides a power of `s`, so it is a nonzerodivisor of `S`.
  obtain ⟨n, -, c, hc⟩ := TauCeti.IsLocalRing.exists_algebraMap_dvd_pow (R := R) hr hs
  have hr₀ : algebraMap R S r ∈ nonZeroDivisors S :=
    (mul_mem_nonZeroDivisors.1 (hc ▸ pow_mem hs₀ n)).1
  have hreg : IsSMulRegular S r := fun x y hxy ↦
    (isRegular_iff_mem_nonZeroDivisors.2 hr₀).left (by simpa [Algebra.smul_def] using hxy)
  have : (Ideal.span {r}).IsMaximal := hr ▸ IsLocalRing.maximalIdeal.isMaximal R
  refine (Module.free_quotSMulTop_iff_free_of_isHausdorff R S
    (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal, hr]; exact Ideal.mem_span_singleton_self r)
    hreg).1 ?_
  let := Ideal.Quotient.field (Ideal.span {r})
  exact Module.Free.of_divisionRing ..
