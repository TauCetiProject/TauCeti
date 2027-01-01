/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FractionalIdeal
import TauCeti.Algebra.Algebra.NatCast

/-!
# The completion of an integral ideal in the integral finite adeles

For a Dedekind domain `R` with fraction field `K`, write `Ô = ∏_v 𝒪_v` for the integral finite
adeles `IsDedekindDomain.FiniteAdeleRing.integralAdeles R K`. An integral ideal `N` of `R`
extends to the ideal `NÔ = N.map (algebraMap R Ô)`, the image of `N ⊗[R] Ô`. No generator of `N`
is chosen.

For `N ≠ ⊥`, the ideal `NÔ` is the trace on `Ô` of the finite adelic extension
`IsDedekindDomain.FiniteAdeleRing.finiteAdelicIdeal` of `N`, viewed as a nonzero fractional ideal.
It is open and closed in `Ô`, its rational points are `N`, and the diagonal map induces a ring
isomorphism `R ⧸ N ≃ Ô ⧸ NÔ`, so `NÔ` has the same index in `Ô` as `N` in `R`. The proofs use
only that `R` is dense in `Ô` and that `aÔ` is open in the finite adeles for every nonzero
`a ∈ R`; no ideal factorization is needed.

## Main declarations

* `IsDedekindDomain.FiniteAdeleRing.completedIdeal`: the ideal `NÔ` of the integral finite
  adeles, together with `completedIdeal_span_singleton` and `completedIdeal_span_natCast` for
  principal ideals `r R` and `M R`.
* `IsDedekindDomain.FiniteAdeleRing.exists_apply_eq_mul_of_mem_completedIdeal`: for `N ⊆ c R`, the
  components of an element of `NÔ` are multiples of `c` in `𝒪_v` at every place `v`.
* `IsDedekindDomain.FiniteAdeleRing.algebraMap_mem_completedIdeal_iff`: for `N ≠ ⊥`, or for every
  `N` when `R` is not a field, the rational points of `NÔ` are the elements of `N`.
* `IsDedekindDomain.FiniteAdeleRing.exists_mem_algebraMap_eq_of_mem_completedIdeal`: under
  the same hypothesis, the elements of `K` whose diagonal image lies in `NÔ` come from `N`.
* `IsDedekindDomain.FiniteAdeleRing.completedIdeal_prod_eq_iInf`: the completion of a product of
  pairwise coprime ideals is the intersection of the completions.
* `IsDedekindDomain.FiniteAdeleRing.coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal`: an integral
  finite adele lies in `NÔ` exactly when it lies in the finite adelic extension of `N`.
* `IsDedekindDomain.FiniteAdeleRing.isOpen_completedIdeal`,
  `IsDedekindDomain.FiniteAdeleRing.isClosed_completedIdeal`: for `N ≠ ⊥`, `NÔ` is open in `Ô`,
  and it is closed for every `N`.
* `IsDedekindDomain.FiniteAdeleRing.quotientEquivQuotientCompletedIdeal`: the diagonal ring
  isomorphism `R ⧸ N ≃ Ô ⧸ NÔ` for `N ≠ ⊥`.
* `IsDedekindDomain.FiniteAdeleRing.integralAdelesToQuotient`: the reduction `Ô → R ⧸ N`
  extending `R → R ⧸ N`, with kernel `NÔ`, for `N ≠ ⊥`. Two residues agree precisely when
  the difference belongs to `NÔ`, and reduction commutes with quotient maps for divisors.
* `IsDedekindDomain.FiniteAdeleRing.cardQuot_completedIdeal`: `[Ô : NÔ] = [R : N]` for `N ≠ ⊥`.
* `IsDedekindDomain.FiniteAdeleRing.natCard_quotient_completedIdeal`: `#(Ô ⧸ NÔ) = N(N)` for
  `N ≠ ⊥`.
* `IsDedekindDomain.FiniteAdeleRing.valued_le_of_mem_completedIdeal`: if `N ⊆ vᵏ`, every element
  of `NÔ` has `v`-adic valuation at most `exp (-k)`.
* `IsDedekindDomain.FiniteAdeleRing.mem_completedIdeal_iff_forall_valued_le`: these local
  valuation bounds characterize membership in `NÔ`, including when `N = ⊥`.
* `IsDedekindDomain.FiniteAdeleRing.mem_completedIdeal_pow_iff`,
  `IsDedekindDomain.FiniteAdeleRing.mem_completedIdeal_finsuppProd_iff`: the completion of a prime
  power `vᵉ` is the bound `exp (-e)` at `v` alone, and the completion of `∏_v vⁿᵛ` is the bound
  `exp (-n v)` at every `v`.
* `IsDedekindDomain.FiniteAdeleRing.mem_completedIdeal_iff_forall_mul_mem`: for `N ≠ ⊥`, an
  element `c` of `Ô` lies in `NÔ` exactly when `c y` is integral for every finite adele `y` with
  `N y` integral.
* `IsDedekindDomain.FiniteAdeleRing.hasBasis_nhds_zero_completedIdeal`: the ideals `NÔ`, `N ≠ ⊥`,
  form a basis of neighbourhoods of `0` in `Ô`.
* `IsDedekindDomain.FiniteAdeleRing.isOpen_span_natCast` and
  `IsDedekindDomain.FiniteAdeleRing.hasBasis_nhds_zero_span_natCast`: over a characteristic-zero
  Dedekind domain, the ideals `M Ô` (`M ≠ 0`) are open in `Ô`, and when `R` has finite quotients
  they form a basis of neighbourhoods of `0` in `Ô`.
* `IsDedekindDomain.FiniteAdeleRing.exists_ne_zero_forall_algebraMap_mul_mem`: every neighbourhood
  of `0` in the finite adeles contains `r Ô` for some nonzero `r ∈ R`.
* `IsDedekindDomain.FiniteAdeleRing.exists_finiteAdelicIdeal_subset_of_mem_nhds_zero`,
  `IsDedekindDomain.FiniteAdeleRing.exists_subset_finiteAdelicIdeal_of_isCompact`: consequently
  the adelic ideals `t Ô` form a basis of neighbourhoods of `0` in the finite adeles, and every
  compact set of finite adeles lies in one of them.
* `IsDedekindDomain.FiniteAdeleRing.zero_mem_closure_setOf_isUnit`: `0` is a limit of finite ideles.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §4, p. 42.
* The reduction `IsDedekindDomain.FiniteAdeleRing.integralAdelesToQuotient` is the map `ρ` of
  `New.exists_reduction_and_idele_generator` in `src/Lib/Adelic/Adeles/LocalFactors.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean), built here on
  `quotientEquivQuotientCompletedIdeal`.
* The criterion for equality of residues and the compatibility with quotient maps are
  from Tau Ceti PR #65190.
-/

public section
noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped nonZeroDivisors

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

variable (K) in
/-- The **completion `NÔ`** of an integral ideal `N` of `R` in the integral finite adeles
`Ô = ∏_v 𝒪_v`: the ideal generated by the image of `N`, that is, the image of `N ⊗[R] Ô`. -/
def completedIdeal (N : Ideal R) : Ideal (integralAdeles R K) :=
  N.map (algebraMap R (integralAdeles R K))

variable (K) in
/-- The completion of an ideal is generated by the image of the ideal. -/
theorem completedIdeal_def (N : Ideal R) :
    completedIdeal K N = N.map (algebraMap R (integralAdeles R K)) :=
  (rfl)

variable (K) in
/-- The completion of the unit ideal is the whole ring of integral finite adeles. -/
@[simp]
theorem completedIdeal_top : completedIdeal K (⊤ : Ideal R) = ⊤ :=
  Ideal.map_top _

variable (K) in
/-- The completion of the zero ideal is zero. -/
@[simp]
theorem completedIdeal_bot : completedIdeal K (⊥ : Ideal R) = ⊥ :=
  Ideal.map_bot

variable (K) in
/-- Completion of ideals is monotone. -/
theorem completedIdeal_mono : Monotone (completedIdeal (R := R) K) :=
  fun _ _ h ↦ Ideal.map_mono h

/-- The completed ideal of a principal ideal `r R` in `Ô` is the principal ideal generated by
`algebraMap R Ô r`. -/
@[simp]
theorem completedIdeal_span_singleton (r : R) :
    completedIdeal K (Ideal.span {r}) = Ideal.span {algebraMap R (integralAdeles R K) r} := by
  rw [completedIdeal_def, Ideal.map_span, Set.image_singleton]

/-- The completed ideal of `(M : R)` in `Ô` is the principal ideal generated by `(M : Ô)`. -/
theorem completedIdeal_span_natCast (M : ℕ) :
    completedIdeal K (Ideal.span {(M : R)}) = Ideal.span {(M : integralAdeles R K)} := by
  rw [completedIdeal_span_singleton, map_natCast]

/-- **Elements of `NÔ` at one place.** If `N ⊆ c R`, then at every finite place `v` the component of
an element of `NÔ` is `c` times an element of `𝒪_v`. -/
theorem exists_apply_eq_mul_of_mem_completedIdeal {N : Ideal R} {c : R}
    (hN : N ≤ Ideal.span {c}) {x : integralAdeles R K} (hx : x ∈ completedIdeal K N)
    (v : HeightOneSpectrum R) :
    ∃ y : v.adicCompletionIntegers K,
      (x : 𝔸ᶠ[R, K]) v = algebraMap R (v.adicCompletion K) c * y := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp
    ((completedIdeal_mono K hN).trans_eq (completedIdeal_span_singleton (K := K) c) hx)
  refine ⟨integralProj K v y, ?_⟩
  simp [-FiniteAdeleRing.algebraMap_apply, algebraMap_apply_eq_algebraMap, mul_comm,
    IsScalarTower.algebraMap_apply R K 𝔸ᶠ[R, K],
    IsScalarTower.algebraMap_apply R K (v.adicCompletion K)]

/-- The image of an element of `N` lies in `NÔ`. -/
theorem algebraMap_mem_completedIdeal {N : Ideal R} {r : R} (hr : r ∈ N) :
    algebraMap R (integralAdeles R K) r ∈ completedIdeal K N :=
  Ideal.mem_map_of_mem _ hr

/-- The diagonal image of `r ∈ R` lies in the finite adelic extension of a nonzero ideal `N`,
viewed as a unit fractional ideal, exactly when `r ∈ N`. -/
theorem algebraMap_mem_finiteAdelicIdeal_mk0_iff {N : Ideal R} (hN : N ≠ ⊥) (r : R) :
    algebraMap R 𝔸ᶠ[R, K] r ∈
        finiteAdelicIdeal (FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩) ↔
      r ∈ N := by
  rw [IsScalarTower.algebraMap_apply R K, algebraMap_mem_finiteAdelicIdeal_iff,
    FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
  refine ⟨fun ⟨s, hs, hsr⟩ ↦ ?_, fun hr ↦ ⟨r, hr, rfl⟩⟩
  rwa [← IsFractionRing.injective R K hsr]

/-- Elements of `NÔ` lie in the finite adelic extension of `N`. -/
theorem coe_mem_finiteAdelicIdeal_of_mem_completedIdeal {N : Ideal R} (hN : N ≠ ⊥)
    {x : integralAdeles R K} (hx : x ∈ completedIdeal K N) :
    (x : 𝔸ᶠ[R, K]) ∈
      finiteAdelicIdeal (FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩) := by
  -- The trace of the adelic extension on `Ô` is an ideal containing the image of `N`.
  let J : Ideal (integralAdeles R K) :=
    (finiteAdelicIdeal (FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩)).comap
      (Algebra.linearMap (integralAdeles R K) 𝔸ᶠ[R, K])
  have hle : completedIdeal K N ≤ J := by
    refine Ideal.map_le_iff_le_comap.mpr fun r hr ↦ ?_
    rw [Ideal.mem_comap, Submodule.mem_comap, Algebra.linearMap_apply,
      ← IsScalarTower.algebraMap_apply]
    exact (algebraMap_mem_finiteAdelicIdeal_mk0_iff hN r).mpr hr
  have hxJ := hle hx
  rwa [Submodule.mem_comap, Algebra.linearMap_apply, Subalgebra.algebraMap_apply] at hxJ

variable (K) in
/-- For `N ≠ ⊥`, the completion `NÔ` is open in the integral finite adeles. -/
theorem isOpen_completedIdeal {N : Ideal R} (hN : N ≠ ⊥) :
    IsOpen (completedIdeal K N : Set (integralAdeles R K)) := by
  obtain ⟨a, haN, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  set c : 𝔸ᶠ[R, K] := algebraMap K 𝔸ᶠ[R, K] (algebraMap R K a)⁻¹
  -- The integral finite adeles `y` with `a⁻¹ y` integral form an open neighbourhood of zero
  -- contained in `aÔ ⊆ NÔ`.
  let U : Set (integralAdeles R K) := {y | c * (y : 𝔸ᶠ[R, K]) ∈ integralAdeles R K}
  have hU : IsOpen U :=
    (isOpen_integralAdeles R K).preimage (continuous_const.mul continuous_subtypeVal)
  have hUN : U ⊆ completedIdeal K N := by
    intro y hy
    have hy' : y = algebraMap R (integralAdeles R K) a * ⟨_, hy⟩ := by
      refine Subtype.ext ?_
      simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
      rw [← mul_assoc, TauCeti.algebraMap_mul_algebraMap_inv
        ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha), one_mul]
    rw [SetLike.mem_coe, hy']
    exact Ideal.mul_mem_right _ _ (algebraMap_mem_completedIdeal haN)
  have h0 : (0 : integralAdeles R K) ∈ U := by
    simpa only [U, Set.mem_ofPred_eq, ZeroMemClass.coe_zero, mul_zero] using
      zero_mem (integralAdeles R K)
  exact (completedIdeal K N).toAddSubgroup.isOpen_of_mem_nhds
    (Filter.mem_of_superset (hU.mem_nhds h0) hUN)

variable (K) in
/-- The completion `NÔ` is closed in the integral finite adeles: for `N ≠ ⊥` it is an open
subgroup, and `0Ô = 0`. -/
theorem isClosed_completedIdeal (N : Ideal R) :
    IsClosed (completedIdeal K N : Set (integralAdeles R K)) := by
  rcases eq_or_ne N ⊥ with rfl | hN
  · rw [completedIdeal_bot, Submodule.bot_coe]
    exact isClosed_singleton
  · exact (completedIdeal K N).toAddSubgroup.isClosed_of_isOpen (isOpen_completedIdeal K hN)

/-- For `N ≠ ⊥`, every integral finite adele is congruent modulo `NÔ` to the diagonal image of an
element of `R`: `R` is dense in `Ô` and `NÔ` is open. -/
theorem exists_sub_mem_completedIdeal {N : Ideal R} (hN : N ≠ ⊥) (x : integralAdeles R K) :
    ∃ r : R, x - algebraMap R (integralAdeles R K) r ∈ completedIdeal K N :=
  (denseRange_algebraMap_integralAdeles R K).exists_mem_open
    ((isOpen_completedIdeal K hN).preimage (continuous_const.sub continuous_id)) ⟨x, by simp⟩

/-- For `N ≠ ⊥`, an integral finite adele lies in the finite adelic extension of `N` exactly when
it lies in `NÔ`. -/
theorem coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal {N : Ideal R} (hN : N ≠ ⊥)
    (x : integralAdeles R K) :
    (x : 𝔸ᶠ[R, K]) ∈
        finiteAdelicIdeal (FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩) ↔
      x ∈ completedIdeal K N := by
  refine ⟨fun hx ↦ ?_, coe_mem_finiteAdelicIdeal_of_mem_completedIdeal hN⟩
  obtain ⟨r, hr⟩ := exists_sub_mem_completedIdeal hN x
  have hrN : r ∈ N := by
    rw [← algebraMap_mem_finiteAdelicIdeal_mk0_iff (K := K) hN]
    have h := sub_mem hx (coe_mem_finiteAdelicIdeal_of_mem_completedIdeal hN hr)
    simpa only [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, sub_sub_cancel] using h
  simpa using add_mem hr (algebraMap_mem_completedIdeal (K := K) hrN)

/-- The rational points of `NÔ` are the elements of `N`, if `N ≠ ⊥` or `R` is not a field. (If `R`
is a field, then `Ô = 0`, so every element of `R` maps into `0Ô`.) -/
theorem algebraMap_mem_completedIdeal_iff {N : Ideal R} (hN : N ≠ ⊥ ∨ ¬ IsField R) {r : R} :
    algebraMap R (integralAdeles R K) r ∈ completedIdeal K N ↔ r ∈ N := by
  rcases eq_or_ne N ⊥ with rfl | hN
  · have hR := hN.resolve_left (not_not_intro rfl)
    simp [Subtype.ext_iff, IsScalarTower.algebraMap_apply R K 𝔸ᶠ[R, K],
      map_eq_zero_iff _ (algebraMap_injective K hR)]
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hN, Subalgebra.coe_algebraMap,
    algebraMap_mem_finiteAdelicIdeal_mk0_iff hN]

/-- If `N ≠ ⊥` or `R` is not a field, an element of `K` whose diagonal image in the finite adeles
lies in `NÔ` is the image of an element of `N`: `K ∩ NÔ = N`. -/
theorem exists_mem_algebraMap_eq_of_mem_completedIdeal {N : Ideal R} (hN : N ≠ ⊥ ∨ ¬ IsField R)
    {x : K} {c : integralAdeles R K} (hc : c ∈ completedIdeal K N)
    (hx : (c : 𝔸ᶠ[R, K]) = algebraMap K 𝔸ᶠ[R, K] x) : ∃ r ∈ N, algebraMap R K r = x := by
  obtain ⟨r, rfl⟩ := (algebraMap_mem_integralAdeles_iff (R := R) x).mp (hx ▸ c.property)
  have hrc : algebraMap R (integralAdeles R K) r = c :=
    Subtype.ext (by rw [hx, Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply R K])
  exact ⟨r, (algebraMap_mem_completedIdeal_iff hN).mp (hrc ▸ hc), rfl⟩

variable (K) in
/-- The completion of a finite product of pairwise coprime ideals is the intersection of their
completions (Chinese remainder theorem in `Ô`). -/
theorem completedIdeal_prod_eq_iInf {ι : Type*} {s : Finset ι} {N : ι → Ideal R}
    (hN : (s : Set ι).Pairwise (Function.onFun IsCoprime N)) :
    completedIdeal K (∏ i ∈ s, N i) = ⨅ i ∈ s, completedIdeal K (N i) := by
  simp only [completedIdeal_def]
  rw [← Ideal.mapHom_apply, map_prod]
  exact Ideal.prod_eq_iInf_of_pairwise_isCoprime fun i hi j hj hij ↦ (hN hi hj hij).map _

variable (K) in
/-- If `N ≠ ⊥` or `R` is not a field, pulling `NÔ` back along the diagonal map recovers `N`. -/
theorem comap_completedIdeal {N : Ideal R} (hN : N ≠ ⊥ ∨ ¬ IsField R) :
    (completedIdeal K N).comap (algebraMap R (integralAdeles R K)) = N :=
  Ideal.ext fun _ ↦ algebraMap_mem_completedIdeal_iff hN

variable (K) in
/-- If `N ≠ ⊥` or `R` is not a field, the kernel of the diagonal map `R → Ô ⧸ NÔ` is `N`. -/
theorem ker_quotientMk_comp_algebraMap {N : Ideal R} (hN : N ≠ ⊥ ∨ ¬ IsField R) :
    RingHom.ker ((Ideal.Quotient.mk (completedIdeal K N)).comp
      (algebraMap R (integralAdeles R K))) = N := by
  rw [← RingHom.comap_ker, Ideal.mk_ker, comap_completedIdeal K hN]

variable (K) in
/-- For `N ≠ ⊥`, the diagonal map `R → Ô ⧸ NÔ` is surjective. -/
theorem quotientMk_comp_algebraMap_surjective {N : Ideal R} (hN : N ≠ ⊥) :
    Function.Surjective ((Ideal.Quotient.mk (completedIdeal K N)).comp
      (algebraMap R (integralAdeles R K))) := fun x ↦ by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨r, hr⟩ := exists_sub_mem_completedIdeal (K := K) hN x
  exact ⟨r, (Ideal.Quotient.eq.mpr hr).symm⟩

variable (K) in
/-- For `N ≠ ⊥`, the diagonal map induces a ring isomorphism `R ⧸ N ≃ Ô ⧸ NÔ`. -/
def quotientEquivQuotientCompletedIdeal {N : Ideal R} (hN : N ≠ ⊥) :
    R ⧸ N ≃+* integralAdeles R K ⧸ completedIdeal K N :=
  (Ideal.quotEquivOfEq (ker_quotientMk_comp_algebraMap K (.inl hN)).symm).trans
    (RingHom.quotientKerEquivOfSurjective (quotientMk_comp_algebraMap_surjective K hN))

/-- The isomorphism `R ⧸ N ≃ Ô ⧸ NÔ` is induced by the diagonal map. -/
@[simp]
theorem quotientEquivQuotientCompletedIdeal_mk {N : Ideal R} (hN : N ≠ ⊥) (r : R) :
    quotientEquivQuotientCompletedIdeal K hN (Ideal.Quotient.mk N r) =
      Ideal.Quotient.mk _ (algebraMap R (integralAdeles R K) r) := by
  rw [quotientEquivQuotientCompletedIdeal, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk, RingHom.comp_apply]

variable (K) in
/-- For a nonzero ideal `N` of `R`, the reduction `Ô → R ⧸ N` of the integral finite adeles:
the quotient map `Ô → Ô ⧸ NÔ` followed by the inverse of `quotientEquivQuotientCompletedIdeal`. -/
def integralAdelesToQuotient {N : Ideal R} (hN : N ≠ ⊥) : integralAdeles R K →+* R ⧸ N :=
  (quotientEquivQuotientCompletedIdeal K hN).symm.toRingHom.comp (Ideal.Quotient.mk _)

/-- The reduction `Ô → R ⧸ N` sends `x` to the preimage of `x mod NÔ` under
`quotientEquivQuotientCompletedIdeal`. -/
theorem integralAdelesToQuotient_apply {N : Ideal R} (hN : N ≠ ⊥) (x : integralAdeles R K) :
    integralAdelesToQuotient K hN x =
      (quotientEquivQuotientCompletedIdeal K hN).symm (Ideal.Quotient.mk _ x) := by
  rw [integralAdelesToQuotient]
  rfl

/-- The isomorphism `R ⧸ N ≃ Ô ⧸ NÔ` sends the reduction of `x` to `x mod NÔ`. -/
@[simp]
theorem quotientEquivQuotientCompletedIdeal_integralAdelesToQuotient {N : Ideal R} (hN : N ≠ ⊥)
    (x : integralAdeles R K) :
    quotientEquivQuotientCompletedIdeal K hN (integralAdelesToQuotient K hN x) =
      Ideal.Quotient.mk _ x := by
  rw [integralAdelesToQuotient_apply, RingEquiv.apply_symm_apply]

/-- The reduction `Ô → R ⧸ N` extends the quotient map `R → R ⧸ N`. -/
@[simp]
theorem integralAdelesToQuotient_algebraMap {N : Ideal R} (hN : N ≠ ⊥) (r : R) :
    integralAdelesToQuotient K hN (algebraMap R (integralAdeles R K) r) =
      Ideal.Quotient.mk N r := by
  rw [← (quotientEquivQuotientCompletedIdeal K hN).injective.eq_iff,
    quotientEquivQuotientCompletedIdeal_integralAdelesToQuotient,
    quotientEquivQuotientCompletedIdeal_mk]

/-- The kernel of the reduction `Ô → R ⧸ N` is `NÔ`. -/
theorem ker_integralAdelesToQuotient {N : Ideal R} (hN : N ≠ ⊥) :
    RingHom.ker (integralAdelesToQuotient K hN) = completedIdeal K N := by
  ext x
  rw [RingHom.mem_ker, ← (quotientEquivQuotientCompletedIdeal K hN).injective.eq_iff, map_zero,
    quotientEquivQuotientCompletedIdeal_integralAdelesToQuotient, Ideal.Quotient.eq_zero_iff_mem]

/-- Two integral adeles have the same residue precisely when their difference
belongs to the completed ideal. -/
theorem integralAdelesToQuotient_eq_iff {I : Ideal R} (hi : I ≠ ⊥)
    {x y : integralAdeles R K} :
    integralAdelesToQuotient K hi x = integralAdelesToQuotient K hi y ↔
      x - y ∈ completedIdeal K I := by
  rw [← RingHom.sub_mem_ker_iff, ker_integralAdelesToQuotient]

/-- Reduction modulo a smaller divisor factors through reduction modulo the original ideal. -/
@[simp]
theorem factor_integralAdelesToQuotient {I J : Ideal R} (h : I ≤ J)
    (hi : I ≠ ⊥) (x : integralAdeles R K) :
    Ideal.Quotient.factor h (integralAdelesToQuotient K hi x) =
      integralAdelesToQuotient K (ne_bot_of_le_ne_bot hi h) x := by
  obtain ⟨a, ha⟩ := exists_sub_mem_completedIdeal hi x
  have hb := completedIdeal_mono K h ha
  rw [← integralAdelesToQuotient_eq_iff hi] at ha
  rw [← integralAdelesToQuotient_eq_iff (ne_bot_of_le_ne_bot hi h)] at hb
  simp only [ha, hb, integralAdelesToQuotient_algebraMap, Ideal.Quotient.factor_mk]

/-- The reduction `Ô → R ⧸ N` is surjective. -/
theorem integralAdelesToQuotient_surjective {N : Ideal R} (hN : N ≠ ⊥) :
    Function.Surjective (integralAdelesToQuotient K hN) := fun x ↦ by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨_, integralAdelesToQuotient_algebraMap hN r⟩

variable (K) in
/-- The reduction `Ô → R ⧸ N` of the integral finite adeles modulo a nonzero ideal `N`, as a
homomorphism of `R`-algebras. -/
noncomputable def integralAdelesToQuotientₐ {N : Ideal R} (hN : N ≠ ⊥) :
    integralAdeles R K →ₐ[R] R ⧸ N :=
  { integralAdelesToQuotient K hN with
    commutes' := fun r ↦ integralAdelesToQuotient_algebraMap hN r }

/-- The underlying function of `integralAdelesToQuotientₐ` is `integralAdelesToQuotient`. -/
@[simp]
theorem integralAdelesToQuotientₐ_apply {N : Ideal R} (hN : N ≠ ⊥) (x : integralAdeles R K) :
    integralAdelesToQuotientₐ K hN x = integralAdelesToQuotient K hN x :=
  (rfl)

/-- The underlying ring homomorphism of `integralAdelesToQuotientₐ` is
`integralAdelesToQuotient`. -/
@[simp]
theorem integralAdelesToQuotientₐ_toRingHom {N : Ideal R} (hN : N ≠ ⊥) :
    (integralAdelesToQuotientₐ K hN : integralAdeles R K →+* R ⧸ N) =
      integralAdelesToQuotient K hN :=
  (rfl)

/-- The kernel of the reduction `Ô → R ⧸ N`, as a homomorphism of `R`-algebras, is `NÔ`. -/
theorem ker_integralAdelesToQuotientₐ {N : Ideal R} (hN : N ≠ ⊥) :
    RingHom.ker (integralAdelesToQuotientₐ K hN : integralAdeles R K →+* R ⧸ N) =
      completedIdeal K N := by
  rw [integralAdelesToQuotientₐ_toRingHom, ker_integralAdelesToQuotient]

variable (K) in
/-- For `N ≠ ⊥`, the completion `NÔ` has the same index in `Ô` as `N` has in `R`. -/
@[simp]
theorem cardQuot_completedIdeal {N : Ideal R} (hN : N ≠ ⊥) :
    (completedIdeal K N).cardQuot = N.cardQuot := by
  rw [Submodule.cardQuot_apply, Submodule.cardQuot_apply,
    Nat.card_congr (quotientEquivQuotientCompletedIdeal K hN).toEquiv]

variable (K) in
/-- For `N ≠ ⊥`, the quotient `Ô ⧸ NÔ` has `Ideal.absNorm N` elements. -/
theorem natCard_quotient_completedIdeal {N : Ideal R} (hN : N ≠ ⊥) :
    Nat.card (integralAdeles R K ⧸ completedIdeal K N) = Ideal.absNorm N := by
  rw [← Submodule.cardQuot_apply, cardQuot_completedIdeal K hN, Ideal.absNorm_of_ne_bot hN]

variable (K) in
/-- For `N ≠ ⊥` with `R ⧸ N` finite, for instance over the ring of integers of a number field,
the quotient `Ô ⧸ NÔ` is finite. -/
theorem finite_quotient_completedIdeal {N : Ideal R} (hN : N ≠ ⊥) [Finite (R ⧸ N)] :
    Finite (integralAdeles R K ⧸ completedIdeal K N) :=
  .of_equiv _ (quotientEquivQuotientCompletedIdeal K hN).toEquiv

/-! ### Local valuation bounds -/

/-- **Elements of `NÔ` are divisible by the local powers dividing `N`.** If `N ⊆ vᵏ` for a finite
place `v`, then every element of `NÔ` has `v`-adic valuation at most `exp (-k)` at `v`: the
elements of `Ô` with this property form an ideal containing the image of `N`. -/
theorem valued_le_of_mem_completedIdeal {N : Ideal R} {v : HeightOneSpectrum R} {k : ℕ}
    (hN : N ≤ v.asIdeal ^ k) {x : integralAdeles R K} (hx : x ∈ completedIdeal K N) :
    Valued.v ((x : 𝔸ᶠ[R, K]) v) ≤ WithZero.exp (-(k : ℤ)) := by
  let J : Ideal (integralAdeles R K) :=
    { carrier := {y | Valued.v ((y : 𝔸ᶠ[R, K]) v) ≤ WithZero.exp (-(k : ℤ))}
      add_mem' := fun {a b} ha hb ↦ by
        simpa only [Set.mem_ofPred_eq, Subalgebra.coe_add, add_apply] using
          (Valuation.map_add _ _ _).trans (max_le ha hb)
      zero_mem' := by simp
      smul_mem' := fun c y hy ↦ by
        have hc : Valued.v ((c : 𝔸ᶠ[R, K]) v) ≤ 1 :=
          (mem_adicCompletionIntegers R K v).mp (mem_integralAdeles.mp c.property v)
        simpa only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, mul_apply,
          Valuation.map_mul] using (mul_le_of_le_one_left' hc).trans hy }
  -- The image of `r ∈ N` has valuation `v.intValuation r ≤ exp (-k)` because `r ∈ vᵏ`.
  have hgen (r : R) (hr : r ∈ N) :
      Valued.v ((algebraMap R (integralAdeles R K) r : 𝔸ᶠ[R, K]) v) ≤ WithZero.exp (-(k : ℤ)) := by
    rw [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply R K, algebraMap_apply,
      valuedAdicCompletion_eq_valuation', valuation_of_algebraMap]
    exact (v.intValuation_le_pow_iff_mem r k).mpr (hN hr)
  -- Membership of `algebraMap R Ô r` in `J.comap (algebraMap R Ô)` is the bound `hgen`.
  exact (Ideal.map_le_iff_le_comap.mpr hgen : completedIdeal K N ≤ J) hx

/-- Membership in a completed ideal is equivalent to the valuation tests at all local prime
powers containing the ideal. For the zero ideal the bounds force every component to vanish. -/
theorem mem_completedIdeal_iff_forall_valued_le {N : Ideal R} {x : integralAdeles R K} :
    x ∈ completedIdeal K N ↔ ∀ (v : HeightOneSpectrum R) (k : ℕ), 0 < k → N ≤ v.asIdeal ^ k →
      Valued.v ((x : 𝔸ᶠ[R, K]) v) ≤ WithZero.exp (-(k : ℤ)) := by
  refine ⟨fun hx _ _ _ hk ↦ valued_le_of_mem_completedIdeal hk hx, ?_⟩
  intro hx
  rcases eq_or_ne N ⊥ with rfl | hN
  · rw [completedIdeal_bot, Submodule.mem_bot]
    apply Subtype.ext
    refine FiniteAdeleRing.ext K fun v ↦ ?_
    by_contra hne
    have hy : Valued.v ((x : 𝔸ᶠ[R, K]) v) ≠ 0 := by simpa using hne
    obtain ⟨k, hk⟩ := exists_nat_gt (-WithZero.log (Valued.v ((x : 𝔸ᶠ[R, K]) v)))
    have hb := hx v (k + 1) (Nat.succ_pos _) bot_le
    rw [← WithZero.exp_log hy, WithZero.exp_le_exp] at hb
    omega
  obtain ⟨a, ha⟩ := exists_sub_mem_completedIdeal hN x
  have haN : a ∈ N := by
    rw [← Ideal.iInf_maxPowDividing_eq hN, Submodule.mem_iInf]
    intro v
    rw [HeightOneSpectrum.maxPowDividing]
    set k := multiplicity v.asIdeal N
    by_cases hk : k = 0
    · rw [hk, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    have hle : N ≤ v.asIdeal ^ k := by
      rw [← Ideal.iInf_maxPowDividing_eq hN]
      exact iInf_le (fun w : HeightOneSpectrum R ↦ w.maxPowDividing N) v
    have hbound := valued_le_of_mem_completedIdeal hle ha
    have ha' : Valued.v ((algebraMap R 𝔸ᶠ[R, K] a) v) ≤ WithZero.exp (-(k : ℤ)) := by
      simpa only [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, sub_apply, sub_sub_cancel] using
        (Valuation.map_sub_le _ (hx v k (Nat.pos_of_ne_zero hk) hle) hbound)
    rw [IsScalarTower.algebraMap_apply R K, algebraMap_apply, valuedAdicCompletion_eq_valuation',
      valuation_of_algebraMap, intValuation_le_pow_iff_mem] at ha'
    exact ha'
  simpa only [sub_add_cancel] using add_mem ha (algebraMap_mem_completedIdeal (K := K) haN)

/-- **The completion of a prime power is a condition at one place.** An integral finite adele lies
in the completion of `vᵉ` exactly when its `v`-adic valuation is at most `exp (-e)`; its
components at the other places are unconstrained. -/
theorem mem_completedIdeal_pow_iff {v : HeightOneSpectrum R} {e : ℕ} {x : integralAdeles R K} :
    x ∈ completedIdeal K (v.asIdeal ^ e) ↔
      Valued.v ((x : 𝔸ᶠ[R, K]) v) ≤ WithZero.exp (-(e : ℤ)) := by
  refine ⟨valued_le_of_mem_completedIdeal le_rfl,
    fun hx ↦ mem_completedIdeal_iff_forall_valued_le.2 fun w k hk hle ↦ ?_⟩
  -- `vᵉ ⊆ wᵏ ⊆ w` with `k > 0` forces `w = v`, and then `k ≤ e`.
  have hvw : v = w := HeightOneSpectrum.ext <| v.isMaximal.eq_of_le w.isPrime.ne_top <|
    w.isPrime.le_of_pow_le (hle.trans (Ideal.pow_le_self hk.ne'))
  subst hvw
  have hke : k ≤ e := (v.asIdeal.pow_right_strictAnti v.ne_bot v.isPrime.ne_top).le_iff_ge.1 hle
  exact hx.trans (WithZero.exp_le_exp.2 (by omega))

/-- **Membership in the completion of `∏_v vⁿᵛ` is tested place by place.** For finitely supported
exponents `n`, an integral finite adele lies in the completion of `∏_v vⁿᵛ` exactly when its
`v`-adic valuation is at most `exp (-n v)` at every finite place `v`. -/
theorem mem_completedIdeal_finsuppProd_iff {n : HeightOneSpectrum R →₀ ℕ}
    {x : integralAdeles R K} :
    x ∈ completedIdeal K (n.prod fun v e ↦ v.asIdeal ^ e) ↔
      ∀ v : HeightOneSpectrum R, Valued.v ((x : 𝔸ᶠ[R, K]) v) ≤ WithZero.exp (-(n v : ℤ)) := by
  have hcop : (n.support : Set (HeightOneSpectrum R)).Pairwise
      (Function.onFun IsCoprime fun v ↦ v.asIdeal ^ n v) := fun v _ w _ hvw ↦
    (v.isCoprime_of_ne w hvw).pow
  rw [Finsupp.prod, completedIdeal_prod_eq_iInf K hcop]
  simp only [Submodule.mem_iInf, mem_completedIdeal_pow_iff]
  refine ⟨fun h v ↦ ?_, fun h v _ ↦ h v⟩
  by_cases hv : v ∈ n.support
  · exact h v hv
  · -- away from the support the bound is `1`, which integrality gives
    rw [Finsupp.notMem_support_iff.1 hv, Nat.cast_zero, neg_zero, WithZero.exp_zero]
    exact (mem_adicCompletionIntegers R K v).1 (mem_integralAdeles.1 x.property v)

/-! ### Multipliers -/

/-- An element `c ∈ NÔ` times an adele `y` with `N y` integral is integral. -/
theorem mul_mem_integralAdeles_of_mem_completedIdeal {N : Ideal R} {c : integralAdeles R K}
    (hc : c ∈ completedIdeal K N) {y : 𝔸ᶠ[R, K]}
    (hy : ∀ b ∈ N, algebraMap R 𝔸ᶠ[R, K] b * y ∈ integralAdeles R K) :
    (c : 𝔸ᶠ[R, K]) * y ∈ integralAdeles R K := by
  rw [completedIdeal_def, Ideal.map, Ideal.span] at hc
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    simpa using hy b hb
  | zero => simp
  | add x x' _ _ hx hx' =>
    rw [Subalgebra.coe_add, add_mul]
    exact add_mem hx hx'
  | smul o x _ hx =>
    rw [smul_eq_mul, Subalgebra.coe_mul, mul_assoc]
    exact mul_mem o.prop hx

/-- **Completed ideals by multipliers.** For `N ≠ ⊥`, an element `c` of `Ô` lies in `NÔ` exactly
when `c y` is integral for every adele `y` with `N y` integral. -/
theorem mem_completedIdeal_iff_forall_mul_mem {N : Ideal R} (hN : N ≠ ⊥)
    {c : integralAdeles R K} :
    c ∈ completedIdeal K N ↔ ∀ y : 𝔸ᶠ[R, K],
      (∀ b ∈ N, algebraMap R 𝔸ᶠ[R, K] b * y ∈ integralAdeles R K) →
        (c : 𝔸ᶠ[R, K]) * y ∈ integralAdeles R K := by
  refine ⟨fun hc y hy ↦ mul_mem_integralAdeles_of_mem_completedIdeal hc hy, fun hc ↦ ?_⟩
  -- `NÔ` is `tÔ` for a finite idele `t` with fractional ideal `N`; test on `y = t⁻¹`
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (R := R) (K := K)
    (FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩)
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hN, mem_finiteAdelicIdeal_iff t ht,
    mul_comm]
  refine hc _ fun b hb ↦ ?_
  rw [mul_comm, ← mem_finiteAdelicIdeal_iff t ht]
  exact (algebraMap_mem_finiteAdelicIdeal_mk0_iff hN b).2 hb

/-! ### Neighbourhoods of zero -/

open Topology in
variable (K) in
/-- **The completed ideals form a basis of neighbourhoods of zero in `Ô`.** For a nonzero ideal
`N`, `NÔ` is an open neighbourhood of `0`; conversely a neighbourhood of `0` in `Ô` contains the
integral finite adeles divisible by `v ^ k v` at finitely many places `v ∈ I`, hence contains `NÔ`
for `N = ∏_{v ∈ I} v ^ k v`. -/
theorem hasBasis_nhds_zero_completedIdeal :
    (𝓝 (0 : integralAdeles R K)).HasBasis (fun N : Ideal R ↦ N ≠ ⊥)
      fun N ↦ (completedIdeal K N : Set (integralAdeles R K)) := by
  refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨N, hN, hNU⟩ ↦
    Filter.mem_of_superset ((isOpen_completedIdeal K hN).mem_nhds (zero_mem _)) hNU⟩⟩
  -- `Ô` is open in `𝔸_f`, so `U` is also a neighbourhood of `0` in `𝔸_f`.
  have hU' : Subtype.val '' U ∈ 𝓝 (0 : 𝔸ᶠ[R, K]) := by
    rw [← ZeroMemClass.coe_zero (integralAdeles R K),
      ← (isOpen_integralAdeles R K).isOpenEmbedding_subtypeVal.map_nhds_eq]
    exact Filter.image_mem_map hU
  obtain ⟨I, k, hIk⟩ := exists_finset_forall_mem_of_mem_nhds_zero hU'
  have hN : ∏ v ∈ I, v.asIdeal ^ k v ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
    exact fun v _ ↦ pow_ne_zero _ (Ideal.zero_eq_bot (R := R) ▸ v.ne_bot)
  refine ⟨∏ v ∈ I, v.asIdeal ^ k v, hN, fun x hx ↦ ?_⟩
  have hle (v : HeightOneSpectrum R) (hv : v ∈ I) :
      ∏ w ∈ I, w.asIdeal ^ k w ≤ v.asIdeal ^ k v :=
    Ideal.prod_le_inf.trans (Finset.inf_le (f := fun w : HeightOneSpectrum R ↦ w.asIdeal ^ k w) hv)
  obtain ⟨y, hyU, hyx⟩ := hIk (x : 𝔸ᶠ[R, K]) x.property fun v hv ↦
    valued_le_of_mem_completedIdeal (hle v hv) hx
  rwa [← Subtype.ext hyx]

/-- For a characteristic-zero Dedekind domain `R`, the ideal `M Ô` generated by a nonzero natural
number `M` is open in `Ô`. -/
theorem isOpen_span_natCast [CharZero R] {M : ℕ} (hM : M ≠ 0) :
    IsOpen (Ideal.span {(M : integralAdeles R K)} : Set (integralAdeles R K)) := by
  rw [← completedIdeal_span_natCast (R := R) (K := K)]
  exact isOpen_completedIdeal K (by simpa using hM)

open Topology in
/-- **Integer ideals form a neighbourhood basis of `0` in `Ô`.** Over a Dedekind domain `R` of
characteristic zero whose quotients by nonzero ideals are finite, the ideals `M Ô` (`M ≠ 0`) form
a basis of neighbourhoods of `0` in `Ô`. -/
theorem hasBasis_nhds_zero_span_natCast [CharZero R] [Ring.HasFiniteQuotients R] :
    (𝓝 (0 : integralAdeles R K)).HasBasis (fun M : ℕ ↦ M ≠ 0) fun M ↦
      (Ideal.span {(M : integralAdeles R K)} : Set (integralAdeles R K)) := by
  refine (hasBasis_nhds_zero_completedIdeal (R := R) K).to_hasBasis (fun N hN ↦ ?_) fun M hM ↦ ?_
  · refine ⟨Ideal.absNorm N, Ideal.absNorm_eq_zero_iff.not.mpr hN, ?_⟩
    rw [← completedIdeal_span_natCast (R := R) (K := K)]
    exact completedIdeal_mono K ((Ideal.span_singleton_le_iff_mem N).mpr (Ideal.absNorm_mem N))
  · exact ⟨Ideal.span {(M : R)}, by simpa using hM, by rw [completedIdeal_span_natCast]⟩

open Topology in
/-- **Small integral multiples.** Every neighbourhood `U` of `0` in the finite adeles contains
`r Ô` for some nonzero `r ∈ R`. -/
theorem exists_ne_zero_forall_algebraMap_mul_mem {U : Set (FiniteAdeleRing R K)} (hU : U ∈ 𝓝 0) :
    ∃ r : R, r ≠ 0 ∧ ∀ a ∈ integralAdeles R K, algebraMap R (FiniteAdeleRing R K) r * a ∈ U := by
  have hU' : Subtype.val ⁻¹' U ∈ 𝓝 (0 : integralAdeles R K) :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨N, hN, hNU⟩ := (hasBasis_nhds_zero_completedIdeal K).mem_iff.1 hU'
  obtain ⟨r, hrN, hr⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  refine ⟨r, hr, fun a ha ↦ ?_⟩
  -- `NÔ` is an ideal of `Ô` containing `r`, so it contains `r a`.
  have hmem := hNU (Ideal.mul_mem_right ⟨a, ha⟩ _ (algebraMap_mem_completedIdeal hrN))
  simpa only [Set.mem_preimage, Subalgebra.coe_mul, Subalgebra.coe_algebraMap] using hmem

/-- The finite idele given by a nonzero element of `R`. -/
private def unitOfNeZero (r : R) (hr : r ≠ 0) : 𝔸ᶠ[R, K]ˣ :=
  Units.map (algebraMap K 𝔸ᶠ[R, K]).toMonoidHom
    (Units.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr))

private theorem coe_unitOfNeZero (r : R) (hr : r ≠ 0) :
    (unitOfNeZero (K := K) r hr : 𝔸ᶠ[R, K]) = algebraMap R 𝔸ᶠ[R, K] r := by
  simp [unitOfNeZero, ← IsScalarTower.algebraMap_apply]

open Topology in
/-- **The adelic ideals form a basis of neighbourhoods of `0`.** Every neighbourhood of `0` in the
finite adeles contains `t Ô` for some finite idele `t`. -/
theorem exists_finiteAdelicIdeal_subset_of_mem_nhds_zero {U : Set 𝔸ᶠ[R, K]} (hU : U ∈ 𝓝 0) :
    ∃ t : 𝔸ᶠ[R, K]ˣ, (finiteAdelicIdeal (toFractionalIdeal t) : Set 𝔸ᶠ[R, K]) ⊆ U := by
  obtain ⟨r, hr, hrU⟩ := exists_ne_zero_forall_algebraMap_mul_mem hU
  refine ⟨unitOfNeZero (K := K) r hr, fun x hx ↦ ?_⟩
  rw [SetLike.mem_coe, mem_finiteAdelicIdeal_iff _ rfl] at hx
  have hx' := hrU _ hx
  rwa [← coe_unitOfNeZero (K := K) r hr, Units.mul_inv_cancel_left] at hx'

variable (R K) in
/-- **There are finite ideles arbitrarily close to `0`** in the ring of finite adeles. -/
theorem zero_mem_closure_setOf_isUnit : (0 : 𝔸ᶠ[R, K]) ∈ closure {x | IsUnit x} := by
  refine mem_closure_iff_nhds.2 fun U hU ↦ ?_
  obtain ⟨t, ht⟩ := exists_finiteAdelicIdeal_subset_of_mem_nhds_zero hU
  exact ⟨t, ht ((mem_finiteAdelicIdeal_iff _ rfl).2 (by simp)), t.isUnit⟩

/-- **Compact sets of finite adeles lie in an adelic ideal.** Every compact set of finite adeles
is contained in `t Ô` for some finite idele `t`. -/
theorem exists_subset_finiteAdelicIdeal_of_isCompact {C : Set 𝔸ᶠ[R, K]} (hC : IsCompact C) :
    ∃ t : 𝔸ᶠ[R, K]ˣ, C ⊆ finiteAdelicIdeal (toFractionalIdeal t) := by
  obtain ⟨b, hb, hC'⟩ := mul_nonZeroDivisor_mem_integralAdeles_of_isCompact hC
  refine ⟨(unitOfNeZero (K := K) b (nonZeroDivisors.ne_zero hb))⁻¹, fun x hx ↦ ?_⟩
  rw [SetLike.mem_coe, mem_finiteAdelicIdeal_iff _ rfl, inv_inv, coe_unitOfNeZero, mul_comm]
  exact hC' x hx

end IsDedekindDomain.FiniteAdeleRing
