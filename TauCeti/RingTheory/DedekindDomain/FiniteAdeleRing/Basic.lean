/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.Topology.Algebra.Algebra
public import TauCeti.RingTheory.Valuation.Pair
public import TauCeti.Topology.Algebra.Algebra.Subalgebra
public import TauCeti.Topology.Algebra.RestrictedProduct.TopologicalSpace
import TauCeti.Topology.Algebra.RestrictedProduct.Reduced
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Approximation
import TauCeti.RingTheory.DedekindDomain.SInteger.Basic

/-!
# The finite adele ring: separation, integral elements, and strong approximation

Mathlib's `IsDedekindDomain.FiniteAdeleRing R K` is the restricted product of the completions
`v.adicCompletion K` over the height one primes `v` of a Dedekind domain `R` with fraction field
`K`, with respect to the integer rings `v.adicCompletionIntegers K`.  This file records basic facts
about it that are not stated in Mathlib:

* the finite adele ring is Hausdorff, since each completion is;
* addition, subtraction, multiplication, powers, and the multiplicative unit are computed place by
  place, and the finite adele ring is reduced, as a restricted product of fields;
* the finite adeles integral at every place form an open `R`-subalgebra `∏_v 𝒪_v`, the integral
  finite adeles, onto which the product of the local integer rings embeds continuously;
* an element of `K` is integral at every finite place exactly when it lies in `R`, so the integral
  finite adeles meet the diagonal copy of `K` in `R`;
* **strong approximation**: `K` is dense in the finite adele ring, and `R` is dense in the integral
  finite adeles;
* consequently `K / R` is the quotient of the finite adeles by the integral finite adeles.

The fourth fact is the finite half of the discreteness of a number field in its adele ring.  The
fifth says that an element of `K` can be made close to a given finite adele `a` at finitely many
places while differing from `a` by an integral element at every other place.  Since the integral
finite adeles are open, it implies that `K` and the integral finite adeles together span the finite
adele ring additively, which with the fourth fact gives `K / R ≃ 𝔸ᶠ / ∏_v 𝒪_v`.  For a number field
the infinite places are what is omitted here: `K` is discrete, not dense, in the full adele ring.

More generally, for a set `S` of finite places, the finite adeles integral outside `S` form an
open and closed `R`-subalgebra `∏_{v ∈ S} K_v × ∏_{v ∉ S} 𝒪_v`, the `S`-integral finite adeles.
The restricted-product condition says exactly that every finite adele is `S`-integral for some
finite `S`, so the finite adele ring is the union of these subalgebras; for finite `S` they carry
the product topology. They meet `K` in the `S`-integers `S.integer K`, which are dense in them by
strong approximation. The case `S = ∅` recovers the integral finite adeles and `R`.

The proof clears denominators: a finite adele `a` has a common denominator `d ∈ R`, and the
integral adele `a * d` is approximated by an element `r ∈ R` at finitely many places by the Chinese
remainder theorem, with enough extra precision at the primes dividing `d` that `r / d`
approximates `a`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.integralAdeles`: the `R`-subalgebra of integral finite adeles,
  with `isOpen_integralAdeles`, `isClosed_integralAdeles`, `isCompact_integralAdeles`, and the
  instance `compactSpace_integralAdeles`; it contains every idempotent finite adele
  (`mem_integralAdeles_of_isIdempotentElem`).
* `IsDedekindDomain.FiniteAdeleRing.integralEmbedding`: the continuous embedding of the product of
  the local integer rings into the finite adeles, with range `integralAdeles`.
* `IsDedekindDomain.FiniteAdeleRing.isValuationPair_integralAdeles`: the integral finite adeles
  form a valuation pair (`Subring.IsValuationPair`) inside the finite adeles.
* `IsDedekindDomain.FiniteAdeleRing.one_apply`, `add_apply`, `neg_apply`, `sub_apply`,
  `mul_apply`, and `pow_apply`: the corresponding operations are computed place by place.
* The instance `IsReduced (FiniteAdeleRing R K)`, from `RestrictedProduct.instIsReduced`.
* `IsDedekindDomain.FiniteAdeleRing.continuous_ofAdicCompletion`: the embedding of the completion
  at a finite place into the finite adeles is continuous.
* `IsDedekindDomain.FiniteAdeleRing.sIntegralAdeles`: the `R`-subalgebra of `S`-integral finite
  adeles, with `isOpen_sIntegralAdeles` and `isClosed_sIntegralAdeles`.
* `IsDedekindDomain.FiniteAdeleRing.mem_sIntegralAdeles_iff_subset` and
  `IsDedekindDomain.FiniteAdeleRing.iSup_sIntegralAdeles`: a finite adele is `S`-integral exactly
  when `S` contains its non-integral places, so the `S`-integral finite adeles over finite `S`
  exhaust the finite adele ring.
* `IsDedekindDomain.FiniteAdeleRing.eventually_mem_sIntegralAdeles`: a finite adele is
  `S`-integral for all sufficiently large finite `S`.
* `IsDedekindDomain.FiniteAdeleRing.isEmbedding_coe_sIntegralAdeles`: for finite `S`, the
  `S`-integral finite adeles carry the product topology.
* `IsDedekindDomain.FiniteAdeleRing.algebraMap_mem_sIntegralAdeles_iff` and
  `IsDedekindDomain.FiniteAdeleRing.algebraMap_mem_integralAdeles_iff`: the diagonal image of
  `x : K` is an `S`-integral finite adele if and only if `x` is an `S`-integer, and an integral
  finite adele if and only if `x` lies in `R`; by `algebraMap_mem_integralAdeles_iff_isIntegral`,
  this means that `x` is integral over `A` when `R` is the integral closure of `A` in `K`.
* `IsDedekindDomain.FiniteAdeleRing.coe_algebraMap_integralAdeles`: the image of `y ∈ R` in the
  integral finite adeles, as a finite adele, is the image of `y` through `K`.
* `IsDedekindDomain.FiniteAdeleRing.mul_nonZeroDivisor_mem_integralAdeles`: a finite adele has a
  common denominator in `R`.
* `IsDedekindDomain.FiniteAdeleRing.exists_mem_nonZeroDivisors_forall_mul_mem_integralAdeles`: so
  has a finite family of finite adeles.
* `IsDedekindDomain.FiniteAdeleRing.mul_nonZeroDivisor_mem_integralAdeles_of_isCompact`: so has a
  compact set of finite adeles.
* `IsDedekindDomain.FiniteAdeleRing.exists_forall_valued_sub_le_and_forall_valued_sub_le_one`:
  strong approximation with explicit precision at finitely many places and integrality everywhere.
* `IsDedekindDomain.FiniteAdeleRing.exists_sub_algebraMap_mem_integralAdeles`: every finite adele
  differs from a diagonal element by an integral finite adele.
* `IsDedekindDomain.FiniteAdeleRing.denseRange_algebraMap`: `K` is dense in the finite adele ring.
* `IsDedekindDomain.FiniteAdeleRing.eq_zero_of_forall_algebraMap_mul_mem_integralAdeles`: a finite
  adele whose multiples by every element of `K` are integral is zero.
* `IsDedekindDomain.FiniteAdeleRing.closure_image_algebraMap_integer` and
  `IsDedekindDomain.FiniteAdeleRing.closure_range_algebraMap`: the closure of the `S`-integers in
  the finite adele ring is the subalgebra of `S`-integral finite adeles, and the closure of `R` is
  the subalgebra of integral finite adeles.
* `IsDedekindDomain.FiniteAdeleRing.quotientEquivQuotientIntegralAdeles`: the `R`-linear
  isomorphism `K / R ≃ 𝔸ᶠ / ∏_v 𝒪_v` induced by the diagonal embedding.
* `IsDedekindDomain.FiniteAdeleRing.AdeleQuotient`: the quotient `𝔸ᶠ / ∏_v 𝒪_v` as an
  `R`-module.

## References

* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §§14–15.
* J. Neukirch, *Algebraic Number Theory*, Chapter I, §3 (the Chinese remainder theorem).
* grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic PBC), file
  `grh/src/Lib/Adelic/Adeles/StrongApproximation.lean`:
  `eq_zero_of_forall_algebraMap_mul_mem_integralAdeles` is adapted from
  `New.eq_zero_of_forall_mul_integral`, stated there for the finite adeles of a number field.
* riemann-hypothesis (https://github.com/leanprover-community/riemann-hypothesis at commit
  `bc0e48a9c6`, Apache 2.0, descended from grh-lean, Copyright 2026 Anthropic, PBC), file
  `src/Lib/GaloisRep/BaseChange/GlobalRoot.lean`: the `IsReduced (FiniteAdeleRing R K)` instance
  is adapted from the step `h_reduced` of
  `New.IsStep.exists_isSelfAdjoint_principalIdele_of_dvd_pow`, stated there for the finite adeles
  of a number field. `eventually_mem_sIntegralAdeles` is adapted from
  `New.Filling.eventually_mem_integralOff` in `src/New/Spanning/MainTerm/FillingLevel.lean` of the
  same repository, stated there for a CM field and for finitely many adeles and an invertible
  matrix at once.
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

open HeightOneSpectrum
open scoped RestrictedProduct

variable (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

instance : T2Space (FiniteAdeleRing R K) :=
  inferInstanceAs <| T2Space <|
    RestrictedProduct (fun v : HeightOneSpectrum R ↦ v.adicCompletion K)
      (fun v ↦ v.adicCompletionIntegers K) Filter.cofinite

variable {R K}

-- `FiniteAdeleRing R K` is a `def` wrapping the restricted product, so
-- the corresponding `RestrictedProduct` lemmas do not apply to it directly;
-- these are their restatements, and like them they hold by `rfl`.
/-- The value of `1 : 𝔸ᶠ[R, K]` at a finite place is `1`. -/
@[simp] theorem one_apply (v : HeightOneSpectrum R) : (1 : FiniteAdeleRing R K) v = 1 := rfl

/-- The value of the zero finite adele at every finite place is zero. -/
@[simp] theorem zero_apply (v : HeightOneSpectrum R) : (0 : FiniteAdeleRing R K) v = 0 := rfl

/-- Addition of finite adeles is computed place by place. -/
@[simp] theorem add_apply (a b : FiniteAdeleRing R K) (v : HeightOneSpectrum R) :
    (a + b) v = a v + b v := rfl

/-- Negation of finite adeles is computed place by place. -/
@[simp] theorem neg_apply (a : FiniteAdeleRing R K) (v : HeightOneSpectrum R) :
    (-a) v = -a v := rfl

/-- Subtraction of finite adeles is computed place by place. -/
@[simp] theorem sub_apply (a b : FiniteAdeleRing R K) (v : HeightOneSpectrum R) :
    (a - b) v = a v - b v := rfl

/-- Multiplication of finite adeles is computed place by place. -/
@[simp] theorem mul_apply (a b : FiniteAdeleRing R K) (v : HeightOneSpectrum R) :
    (a * b) v = a v * b v := rfl

/-- Powers of finite adeles are computed place by place. -/
@[simp] theorem pow_apply (a : FiniteAdeleRing R K) (n : ℕ) (v : HeightOneSpectrum R) :
    (a ^ n) v = a v ^ n := rfl

/-- The finite adele ring is reduced, as a restricted product of completions, which are reduced
(`RestrictedProduct.instIsReduced`). -/
instance : IsReduced (FiniteAdeleRing R K) :=
  inferInstanceAs <| IsReduced <|
    RestrictedProduct (fun v : HeightOneSpectrum R ↦ v.adicCompletion K)
      (fun v ↦ v.adicCompletionIntegers K) Filter.cofinite

variable (R K) in
/-- The **integral finite adeles** `∏_v 𝒪_v`: the finite adeles that are integral at every finite
place, as an `R`-subalgebra of the finite adele ring. -/
def integralAdeles : Subalgebra R (FiniteAdeleRing R K) where
  carrier := {a | ∀ v, a v ∈ v.adicCompletionIntegers K}
  mul_mem' ha hb v := by
    rw [mul_apply]
    exact mul_mem (ha v) (hb v)
  add_mem' ha hb v := by
    rw [add_apply]
    exact add_mem (ha v) (hb v)
  algebraMap_mem' r v := by
    rw [IsScalarTower.algebraMap_apply R K, algebraMap_apply]
    exact v.coe_mem_adicCompletionIntegers r

/-- A finite adele is integral exactly when it is integral at every finite place. -/
@[simp]
theorem mem_integralAdeles {a : FiniteAdeleRing R K} :
    a ∈ integralAdeles R K ↔ ∀ v, a v ∈ v.adicCompletionIntegers K :=
  Iff.rfl

variable (R K) in
/-- The integral finite adeles, as a set. -/
theorem coe_integralAdeles :
    (integralAdeles R K : Set (FiniteAdeleRing R K)) =
      {a | ∀ v, a v ∈ v.adicCompletionIntegers K} :=
  (rfl)

/-- An idempotent finite adele is integral: each of its components is `0` or `1`. -/
theorem mem_integralAdeles_of_isIdempotentElem {e : FiniteAdeleRing R K}
    (he : IsIdempotentElem e) : e ∈ integralAdeles R K := mem_integralAdeles.2 fun v ↦ by
  have hv : IsIdempotentElem (e v) := by rw [IsIdempotentElem, ← mul_apply, he.eq]
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 hv with h | h <;> rw [h]
  exacts [zero_mem _, one_mem _]

/-- The product of the local integer rings embedded continuously in the finite adele ring. Its
range is the subalgebra `integralAdeles` of finite adeles integral at every finite place. -/
noncomputable def integralEmbedding :
    (∀ v : HeightOneSpectrum R, v.adicCompletionIntegers K) →A[ℤ] FiniteAdeleRing R K where
  toFun := RestrictedProduct.structureMap
    (fun v : HeightOneSpectrum R ↦ v.adicCompletion K)
    (fun v ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))) Filter.cofinite
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  cont := RestrictedProduct.isEmbedding_structureMap.continuous

/-- The integral embedding is evaluated place by place. -/
@[simp]
theorem integralEmbedding_apply
    (x : ∀ v : HeightOneSpectrum R, v.adicCompletionIntegers K) (v : HeightOneSpectrum R) :
    integralEmbedding (R := R) (K := K) x v = x v :=
  RestrictedProduct.structureMap_apply _ _ v

/-- The product of the local integer rings embeds into the finite adele ring. -/
theorem isEmbedding_integralEmbedding :
    Topology.IsEmbedding (integralEmbedding (R := R) (K := K)) :=
  RestrictedProduct.isEmbedding_structureMap

/-- The embedding of the product of the local integer rings into the finite adeles is continuous. -/
@[continuity, fun_prop]
theorem continuous_integralEmbedding :
    Continuous (integralEmbedding (R := R) (K := K)) :=
  map_continuous (integralEmbedding (R := R) (K := K))

/-- The range of the integral embedding is the subalgebra of integral finite adeles. -/
theorem range_integralEmbedding :
    Set.range (integralEmbedding (R := R) (K := K)) = integralAdeles R K :=
  RestrictedProduct.range_structureMap _ _

variable (R K) in
/-- The integral finite adeles `Ô` form a valuation pair inside the finite adeles: for any two
finite adeles `a` and `b` there is an idempotent `e ∈ Ô` such that `a` and `b` are `Ô`-multiples
of `a - e (a - b)`. -/
theorem isValuationPair_integralAdeles : (integralAdeles R K).toSubring.IsValuationPair := by
  -- the injection of `𝔸_f` into the full product of the completions
  let f : FiniteAdeleRing R K →+* ∀ v : HeightOneSpectrum R, v.adicCompletion K :=
    RingHom.pi (fun v ↦ RestrictedProduct.evalRingHom _ v)
  have hf (a : FiniteAdeleRing R K) (v : HeightOneSpectrum R) : f a v = a v := rfl
  let O : Subring (∀ v : HeightOneSpectrum R, v.adicCompletion K) :=
    ⨅ v : HeightOneSpectrum R, (v.adicCompletionIntegers K).toSubring.comap (Pi.evalRingHom _ v)
  have hO (x : ∀ v : HeightOneSpectrum R, v.adicCompletion K) :
      x ∈ O ↔ ∀ v, x v ∈ v.adicCompletionIntegers K := by
    simp [O, Subring.mem_iInf]
  have hOf : O ≤ f.range := fun x hx ↦
    ⟨integralEmbedding fun v ↦ ⟨x v, (hO x).1 hx v⟩, funext fun v ↦ by simp [hf]⟩
  have hcomap : (integralAdeles R K).toSubring = O.comap f := by
    ext a
    simp [hO, hf]
  rw [hcomap]
  exact (Subring.IsValuationPair.pi fun v ↦
    (v.adicCompletionIntegers K).isValuationPair_toSubring).comap
      (fun a b h ↦ DFunLike.ext _ _ fun v ↦ by simpa [hf] using congrFun h v) hOf

variable (K) in
/-- The embedding of the completion at a finite place into the finite adele ring is continuous: it
is the coordinate inclusion `RestrictedProduct.mulSingle v`. -/
@[continuity, fun_prop]
theorem continuous_ofAdicCompletion (v : HeightOneSpectrum R) :
    Continuous (ofAdicCompletion K v) := by
  let _ : DecidableEq (HeightOneSpectrum R) := Classical.decEq _
  exact TauCeti.continuous_restrictedProduct_mulSingle
    (fun w : HeightOneSpectrum R ↦ w.adicCompletionIntegers K) v

/-- The integral finite adeles are compact when every local integer ring is compact. -/
theorem isCompact_integralAdeles
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)] :
    IsCompact (integralAdeles R K : Set (FiniteAdeleRing R K)) := by
  rw [← range_integralEmbedding]
  exact isCompact_range (continuous_integralEmbedding (R := R) (K := K))

/-- The integral finite adeles form a compact space when every local integer ring is compact. -/
instance compactSpace_integralAdeles
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)] :
    CompactSpace (integralAdeles R K) :=
  isCompact_iff_compactSpace.mp isCompact_integralAdeles

/-! ### `S`-integral finite adeles -/

variable (R K) in
/-- The **`S`-integral finite adeles** `∏_{v ∈ S} K_v × ∏_{v ∉ S} 𝒪_v`: the finite adeles that are
integral at every finite place outside `S`, as an `R`-subalgebra of the finite adele ring. For
`S = ∅` these are the integral finite adeles, and every finite adele is `S`-integral for some
finite `S`. -/
def sIntegralAdeles (S : Set (HeightOneSpectrum R)) : Subalgebra R (FiniteAdeleRing R K) where
  carrier := {a | ∀ v ∉ S, a v ∈ v.adicCompletionIntegers K}
  mul_mem' ha hb v hv := by
    rw [mul_apply]
    exact mul_mem (ha v hv) (hb v hv)
  add_mem' ha hb v hv := by
    rw [add_apply]
    exact add_mem (ha v hv) (hb v hv)
  algebraMap_mem' r v _ := (integralAdeles R K).algebraMap_mem r v

/-- A finite adele is `S`-integral exactly when it is integral at every finite place outside
`S`. -/
@[simp]
theorem mem_sIntegralAdeles {S : Set (HeightOneSpectrum R)} {a : FiniteAdeleRing R K} :
    a ∈ sIntegralAdeles R K S ↔ ∀ v ∉ S, a v ∈ v.adicCompletionIntegers K :=
  Iff.rfl

variable (R K) in
/-- The `∅`-integral finite adeles are the integral finite adeles. -/
@[simp]
theorem sIntegralAdeles_empty : sIntegralAdeles R K ∅ = integralAdeles R K := by
  ext a
  simp

variable (R K) in
/-- Every finite adele is integral outside the set of all finite places. -/
@[simp]
theorem sIntegralAdeles_univ : sIntegralAdeles R K Set.univ = ⊤ := by
  ext a
  simp

variable (R K) in
/-- Allowing more non-integral places gives more `S`-integral finite adeles. -/
theorem sIntegralAdeles_mono : Monotone (sIntegralAdeles R K) :=
  fun _ _ hST _ ha v hv ↦ ha v fun hvS ↦ hv (hST hvS)

/-- **The restricted-product condition, in terms of `S`-integral adeles.** A finite adele is
`S`-integral exactly when `S` contains the finitely many places
(`IsDedekindDomain.FiniteAdeleRing.finite_valued_one_lt`) at which it is not integral. -/
theorem mem_sIntegralAdeles_iff_subset {S : Set (HeightOneSpectrum R)}
    {a : FiniteAdeleRing R K} :
    a ∈ sIntegralAdeles R K S ↔ {v | 1 < Valued.v (a v)} ⊆ S := by
  simp only [mem_sIntegralAdeles, mem_adicCompletionIntegers, Set.subset_def, Set.mem_ofPred_eq]
  exact forall_congr' fun v ↦ by rw [not_imp_comm, not_le]

/-- Every finite adele is `S`-integral for some finite set `S` of places. -/
theorem exists_finset_mem_sIntegralAdeles (a : FiniteAdeleRing R K) :
    ∃ S : Finset (HeightOneSpectrum R), a ∈ sIntegralAdeles R K S :=
  ⟨(finite_valued_one_lt a).toFinset,
    mem_sIntegralAdeles_iff_subset.mpr (finite_valued_one_lt a).coe_toFinset.ge⟩

/-- Every finite adele is `S`-integral for all sufficiently large finite sets `S` of places. -/
theorem eventually_mem_sIntegralAdeles (a : FiniteAdeleRing R K) :
    ∀ᶠ S : Finset (HeightOneSpectrum R) in Filter.atTop, a ∈ sIntegralAdeles R K S := by
  obtain ⟨S₀, hS₀⟩ := exists_finset_mem_sIntegralAdeles a
  filter_upwards [Filter.eventually_ge_atTop S₀] with S hS
  exact sIntegralAdeles_mono R K (Finset.coe_subset.2 hS) hS₀

variable (R K) in
/-- The finite adele ring is the union of its `S`-integral subalgebras over finite sets `S` of
places. -/
theorem iSup_sIntegralAdeles :
    ⨆ S : Finset (HeightOneSpectrum R), sIntegralAdeles R K S = ⊤ :=
  eq_top_iff.mpr fun a _ ↦
    let ⟨S, hS⟩ := exists_finset_mem_sIntegralAdeles a
    Algebra.mem_iSup_of_mem S hS

variable (R K) in
/-- The `S`-integral finite adeles are open in the finite adele ring, for every set `S`. -/
theorem isOpen_sIntegralAdeles (S : Set (HeightOneSpectrum R)) :
    IsOpen (sIntegralAdeles R K S : Set (FiniteAdeleRing R K)) :=
  RestrictedProduct.isOpen_forall_imp_mem (fun _ ↦ Valued.isOpen_valuationSubring _)

variable (R K) in
/-- The `S`-integral finite adeles are closed in the finite adele ring, being an open subgroup. -/
theorem isClosed_sIntegralAdeles (S : Set (HeightOneSpectrum R)) :
    IsClosed (sIntegralAdeles R K S : Set (FiniteAdeleRing R K)) :=
  AddSubgroup.isClosed_of_isOpen (sIntegralAdeles R K S).toSubring.toAddSubgroup
    (isOpen_sIntegralAdeles R K S)

variable (R K) in
/-- The integral finite adeles are open in the finite adele ring. -/
theorem isOpen_integralAdeles : IsOpen (integralAdeles R K : Set (FiniteAdeleRing R K)) :=
  sIntegralAdeles_empty R K ▸ isOpen_sIntegralAdeles R K ∅

variable (R K) in
/-- The integral finite adeles are closed in the finite adele ring, being an open subgroup. -/
theorem isClosed_integralAdeles : IsClosed (integralAdeles R K : Set (FiniteAdeleRing R K)) :=
  sIntegralAdeles_empty R K ▸ isClosed_sIntegralAdeles R K ∅

/-- **For finite `S`, the `S`-integral finite adeles carry the product topology** of
`∏_{v ∈ S} K_v × ∏_{v ∉ S} 𝒪_v`: reading off all components embeds them topologically into the
full product `∏_v K_v`. Finiteness of `S` cannot be dropped in general: for `S = Set.univ` this
would say that the whole finite adele ring carries the product topology. -/
theorem isEmbedding_coe_sIntegralAdeles {S : Set (HeightOneSpectrum R)} (hS : S.Finite) :
    Topology.IsEmbedding fun a : sIntegralAdeles R K S ↦ ⇑(a : FiniteAdeleRing R K) :=
  TauCeti.isEmbedding_restrictedProduct_coe_comp
    (Filter.le_principal_iff.mpr hS.compl_mem_cofinite) Topology.IsEmbedding.subtypeVal fun a ↦
        a.property

/-- The diagonal image of an element of `K` in the finite adele ring is `S`-integral exactly when
the element is an `S`-integer: the `S`-integral finite adeles meet `K` in `S.integer K`. It takes
priority over the place-by-place unfolding `mem_sIntegralAdeles` as a `simp` lemma. -/
@[simp high]
theorem algebraMap_mem_sIntegralAdeles_iff (S : Set (HeightOneSpectrum R)) (x : K) :
    algebraMap K (FiniteAdeleRing R K) x ∈ sIntegralAdeles R K S ↔ x ∈ S.integer K := by
  simp only [mem_sIntegralAdeles, algebraMap_apply, mem_adicCompletionIntegers,
    valuedAdicCompletion_eq_valuation', Set.mem_integer_iff]

/-- The diagonal reciprocal of `a ≠ 0` is integral outside `S` exactly when every height-one
prime containing `a` belongs to `S`. -/
theorem algebraMap_inv_mem_sIntegralAdeles_iff {a : R} (ha : a ≠ 0)
    {S : Set (HeightOneSpectrum R)} :
    algebraMap K (FiniteAdeleRing R K) (algebraMap R K a)⁻¹ ∈ sIntegralAdeles R K S ↔
      {v : HeightOneSpectrum R | a ∈ v.asIdeal} ⊆ S := by
  rw [algebraMap_mem_sIntegralAdeles_iff, Set.mem_integer_iff]
  have hv (v : HeightOneSpectrum R) :
      v.valuation K (algebraMap R K a)⁻¹ ≤ 1 ↔ a ∉ v.asIdeal := by
    simpa only [map_one, one_div] using
      v.valuation_div_le_one_iff K 1 ha (fun _ ↦ v.asIdeal.ne_top_iff_one.mp v.isPrime.ne_top)
  simp only [hv, Set.subset_def, Set.mem_ofPred_eq]
  exact ⟨fun h v hmem ↦ by_contra fun hvS ↦ h v hvS hmem,
    fun h v hvS hmem ↦ hvS (h v hmem)⟩

/-- The diagonal image of an element of `K` in the finite adele ring is integral exactly when the
element lies in `R`: the integral finite adeles meet `K` in `R`. It takes priority over the
place-by-place unfolding `mem_integralAdeles` as a `simp` lemma. -/
@[simp high]
theorem algebraMap_mem_integralAdeles_iff (x : K) :
    algebraMap K (FiniteAdeleRing R K) x ∈ integralAdeles R K ↔ x ∈ (algebraMap R K).range := by
  rw [← sIntegralAdeles_empty, algebraMap_mem_sIntegralAdeles_iff, Set.mem_integer_empty_iff,
    RingHom.mem_range]

/-- If `R` is the integral closure of `A` in `K`, the diagonal image of an element of `K` in the
finite adele ring is integral exactly when the element is integral over `A`. For a number field `K`
this applies to `A = ℤ` and `R = 𝓞 K`. -/
theorem algebraMap_mem_integralAdeles_iff_isIntegral (A : Type*) [CommRing A] [Algebra A K]
    [IsIntegralClosure R A K] {x : K} :
    algebraMap K (FiniteAdeleRing R K) x ∈ integralAdeles R K ↔ IsIntegral A x := by
  rw [algebraMap_mem_integralAdeles_iff, RingHom.mem_range,
    ← IsIntegralClosure.isIntegral_iff (R := A) (A := R)]

/-- The image of `y ∈ R` in the integral finite adeles, viewed as a finite adele, is the
image of `y` in `K` viewed as a principal finite adele. -/
theorem coe_algebraMap_integralAdeles (y : R) :
    (algebraMap R (integralAdeles R K) y : FiniteAdeleRing R K) =
      algebraMap K (FiniteAdeleRing R K) (algebraMap R K y) := by
  rw [Subalgebra.coe_algebraMap, ← IsScalarTower.algebraMap_apply]

/-- Subtracting the diagonal image of `x + y`, for `y ∈ R`, from a finite adele that is integral
after subtracting the diagonal image of `x` keeps it integral. -/
theorem sub_algebraMap_add_algebraMap_mem_integralAdeles {f : FiniteAdeleRing R K} {x : K}
    (hx : f - algebraMap K (FiniteAdeleRing R K) x ∈ integralAdeles R K) (y : R) :
    f - algebraMap K (FiniteAdeleRing R K) (x + algebraMap R K y) ∈ integralAdeles R K := by
  rw [map_add, ← IsScalarTower.algebraMap_apply R K (FiniteAdeleRing R K), sub_add_eq_sub_sub]
  exact sub_mem hx ((integralAdeles R K).algebraMap_mem y)

variable (K) in
/-- If `R` is not a field, the diagonal map `K → 𝔸_f` is injective: `R` then has a maximal
ideal, hence a finite place, and `K` embeds in its completion there. -/
theorem algebraMap_injective (hR : ¬ IsField R) :
    Function.Injective (algebraMap K (FiniteAdeleRing R K)) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  let v : HeightOneSpectrum R := ⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM hR⟩
  exact fun x y h ↦ by simpa using congr($h v)

end IsDedekindDomain.FiniteAdeleRing

/-! ### Strong approximation -/

namespace IsDedekindDomain

open HeightOneSpectrum WithZero Topology

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

namespace FiniteAdeleRing

/-- **A finite adele has a common denominator**: some nonzero divisor `b` of `R` makes `a * b`
an integral finite adele. -/
theorem mul_nonZeroDivisor_mem_integralAdeles (a : FiniteAdeleRing R K) :
    ∃ b ∈ nonZeroDivisors R, a * algebraMap R (FiniteAdeleRing R K) b ∈ integralAdeles R K := by
  classical
  -- `a` is integral outside a finite set of places, and each of those has its own denominator
  have hT : {v | a v ∉ v.adicCompletionIntegers K}.Finite := Filter.eventually_cofinite.mp
      a.property
  choose b hb0 hb using fun v ↦
    adicCompletion.mul_nonZeroDivisor_mem_adicCompletionIntegers v (a v)
  refine ⟨∏ v ∈ hT.toFinset, b v, prod_mem fun v _ ↦ hb0 v, mem_integralAdeles.mpr fun v ↦ ?_⟩
  -- by definition, the `v`-component of `algebraMap R 𝔸ᶠ[R, K] b` is `algebraMap R K_v b`
  change a v * algebraMap R (v.adicCompletion K) _ ∈ _
  by_cases hv : v ∈ hT.toFinset
  · rw [← Finset.mul_prod_erase _ _ hv, map_mul, ← mul_assoc]
    exact mul_mem (hb v) (v.coe_mem_adicCompletionIntegers _)
  · exact mul_mem (by simpa using hv) (v.coe_mem_adicCompletionIntegers _)

/-- **A finite family of finite adeles has a common denominator**: some nonzero divisor `b` of `R`
makes every `a i * b` an integral finite adele. -/
theorem exists_mem_nonZeroDivisors_forall_mul_mem_integralAdeles {ι : Type*} [Finite ι]
    (a : ι → FiniteAdeleRing R K) :
    ∃ b ∈ nonZeroDivisors R, ∀ i, a i * algebraMap R (FiniteAdeleRing R K) b ∈
      integralAdeles R K := by
  classical
  cases nonempty_fintype ι
  choose b hb0 hb using fun i ↦ mul_nonZeroDivisor_mem_integralAdeles (a i)
  refine ⟨∏ i, b i, prod_mem fun i _ ↦ hb0 i, fun i ↦ ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul, ← mul_assoc]
  exact mul_mem (hb i) (Subalgebra.algebraMap_mem _ _)

/-- **A compact set of finite adeles has a common denominator**: some nonzero divisor `b` of `R`
makes `a * b` an integral finite adele for every `a` in the set. -/
theorem mul_nonZeroDivisor_mem_integralAdeles_of_isCompact {s : Set (FiniteAdeleRing R K)}
    (hs : IsCompact s) : ∃ b ∈ nonZeroDivisors R,
      ∀ a ∈ s, a * algebraMap R (FiniteAdeleRing R K) b ∈ integralAdeles R K := by
  classical
  choose d hd0 hd using mul_nonZeroDivisor_mem_integralAdeles (R := R) (K := K)
  -- the open sets on which a single denominator `d a` works cover `s`
  obtain ⟨t, hst⟩ := hs.elim_finite_subcover
    (fun a ↦ (· * algebraMap R (FiniteAdeleRing R K) (d a)) ⁻¹'
      (integralAdeles R K : Set (FiniteAdeleRing R K)))
    (fun a ↦ (isOpen_integralAdeles R K).preimage (continuous_id.mul continuous_const))
    fun a _ ↦ Set.mem_iUnion.mpr ⟨a, Set.mem_preimage.mpr (hd a)⟩
  refine ⟨∏ a ∈ t, d a, prod_mem fun a _ ↦ hd0 a, fun y hy ↦ ?_⟩
  obtain ⟨a, ha, hya⟩ := Set.mem_iUnion₂.mp (hst hy)
  rw [← Finset.mul_prod_erase _ _ ha, map_mul, ← mul_assoc]
  exact mul_mem hya ((integralAdeles R K).algebraMap_mem _)

/-- **Strong approximation for the finite adeles, in explicit form.** Every finite adele `a` is
approximated by an element `x` of `K` to any prescribed precision at finitely many places, while
`x - a` is integral at every place. -/
theorem exists_forall_valued_sub_le_and_forall_valued_sub_le_one (a : FiniteAdeleRing R K)
    (s : Finset (HeightOneSpectrum R))
    (n : HeightOneSpectrum R → ℕ) :
    ∃ x : K, (∀ v ∈ s, Valued.v (algebraMap K (v.adicCompletion K) x - a v) ≤ exp (-(n v : ℤ))) ∧
      ∀ v, Valued.v (algebraMap K (v.adicCompletion K) x - a v) ≤ 1 := by
  classical
  -- `a` has a common denominator `d`
  obtain ⟨d, hd0, hda⟩ := mul_nonZeroDivisor_mem_integralAdeles a
  -- by definition, the `v`-component of `algebraMap R 𝔸ᶠ[R, K] d` is `algebraMap R K_v d`
  replace hda (v : HeightOneSpectrum R) :
      a v * algebraMap R (v.adicCompletion K) d ∈ v.adicCompletionIntegers K :=
    mem_integralAdeles.mp hda v
  replace hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd0
  -- `d` is a unit outside the finite set `D` of primes dividing it
  have hD : {v : HeightOneSpectrum R | v.asIdeal ∣ Ideal.span {d}}.Finite :=
    Ideal.finite_factors (by rwa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])
  set N : HeightOneSpectrum R → ℕ := fun v ↦ multiplicity v.asIdeal (Ideal.span {d})
  have hvd (v : HeightOneSpectrum R) :
      Valued.v (algebraMap R (v.adicCompletion K) d) = exp (-(N v : ℤ)) := by
    rw [valuedAdicCompletion_eq_valuation, valuation_of_algebraMap,
      v.intValuation_eq_exp_neg_multiplicity hd0]
  -- approximate `a * d` by `r ∈ R` on `s ∪ D`, with the extra precision `N` absorbing `d`
  obtain ⟨r, hr⟩ := HeightOneSpectrum.exists_forall_valued_sub_le (s ∪ hD.toFinset)
    (fun v ↦ ⟨a v * algebraMap R (v.adicCompletion K) d, hda v⟩) (fun v ↦ n v + N v)
  refine ⟨algebraMap R K r / algebraMap R K d, ?_⟩
  have key (v : HeightOneSpectrum R) :
      Valued.v (algebraMap K (v.adicCompletion K) (algebraMap R K r / algebraMap R K d) - a v) *
        exp (-(N v : ℤ)) =
      Valued.v (a v * algebraMap R (v.adicCompletion K) d -
        algebraMap R (v.adicCompletion K) r) := by
    have hd : algebraMap R (v.adicCompletion K) d ≠ 0 := fun h ↦
      exp_ne_zero (by rw [← hvd v, h, map_zero])
    rw [← hvd v, ← map_mul, map_div₀, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, sub_mul, div_mul_cancel₀ _ hd, Valuation.map_sub_swap]
  have hS : ∀ v ∈ s ∪ hD.toFinset,
      Valued.v (algebraMap K (v.adicCompletion K) (algebraMap R K r / algebraMap R K d) - a v) ≤
        exp (-(n v : ℤ)) := fun v hv ↦ by
    have hrv := hr v hv
    rw [← key v, Nat.cast_add, neg_add, exp_add] at hrv
    exact le_of_mul_le_mul_right hrv exp_pos
  refine ⟨fun v hv ↦ hS v (Finset.mem_union_left _ hv), fun v ↦ ?_⟩
  by_cases hv : v ∈ s ∪ hD.toFinset
  · exact (hS v hv).trans (exp_le_one_iff.mpr (by omega))
  · have hN : N v = 0 := multiplicity_eq_zero_of_not_dvd fun h ↦
      hv (Finset.mem_union_right _ (hD.mem_toFinset.mpr h))
    have hkey := key v
    rw [hN, Nat.cast_zero, neg_zero, exp_zero, mul_one] at hkey
    rw [hkey]
    exact Valuation.map_sub_le _ (hda v) (v.coe_mem_adicCompletionIntegers r)

/-- Every finite adele differs from a diagonal element by an integral finite adele. -/
theorem exists_forall_sub_algebraMap_mem_adicCompletionIntegers (a : FiniteAdeleRing R K) :
    ∃ x : K, ∀ v, a v - algebraMap K (v.adicCompletion K) x ∈
      v.adicCompletionIntegers K := by
  obtain ⟨x, -, hx⟩ :=
    exists_forall_valued_sub_le_and_forall_valued_sub_le_one a ∅ (fun _ ↦ 0)
  refine ⟨x, fun v ↦ ?_⟩
  have hxa : algebraMap K (v.adicCompletion K) x - a v ∈
      v.adicCompletionIntegers K := by
    rw [mem_adicCompletionIntegers]
    exact hx v
  simpa only [neg_sub] using neg_mem hxa

/-- Every finite adele differs from a diagonal element by an element of the subalgebra
`integralAdeles` of integral finite adeles. -/
theorem exists_sub_algebraMap_mem_integralAdeles (a : FiniteAdeleRing R K) :
    ∃ x : K, a - algebraMap K (FiniteAdeleRing R K) x ∈ integralAdeles R K :=
  (exists_forall_sub_algebraMap_mem_adicCompletionIntegers a).imp fun _ hx ↦
    mem_integralAdeles.mpr fun v ↦ by
      rw [sub_apply, algebraMap_apply]
      exact hx v

/-- **Every neighbourhood of `0` in the finite adele ring contains a basic congruence
neighbourhood.**  There are a finite set `I` of places and exponents `n` such that every finite
adele integral at every place, with `v`-adic valuation at most `exp (-n v)` at each `v ∈ I`, lies in
the neighbourhood. -/
theorem exists_finset_forall_mem_of_mem_nhds_zero {U : Set (FiniteAdeleRing R K)} (hU : U ∈ 𝓝 0) :
    ∃ (I : Finset (HeightOneSpectrum R)) (n : HeightOneSpectrum R → ℕ),
      ∀ a ∈ integralAdeles R K, (∀ v ∈ I, Valued.v (a v) ≤ exp (-(n v : ℤ))) → a ∈ U := by
  have hopen (v : HeightOneSpectrum R) :
      IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    Valued.isOpen_valuationSubring _
  -- `FiniteAdeleRing R K` is by definition the restricted product, so its neighbourhoods of `0`
  -- are images of neighbourhoods of `0` in the product of the `𝒪_v`
  have hU1 : integralEmbedding (R := R) (K := K) ⁻¹' U ∈ 𝓝 0 :=
    (RestrictedProduct.nhds_zero_eq_map_structureMap (fun v : HeightOneSpectrum R ↦
      v.adicCompletion K) (B := fun v ↦ v.adicCompletionIntegers K) hopen).ge hU
  rw [nhds_pi, Filter.mem_pi] at hU1
  obtain ⟨I, hI, t, ht, hIt⟩ := hU1
  choose n hn using fun v ↦ exists_maximalIdeal_pow_subset_of_mem_nhds v (ht v)
  refine ⟨hI.toFinset, n, fun a ha hav ↦ ?_⟩
  let w : ∀ v : HeightOneSpectrum R, v.adicCompletionIntegers K := fun v ↦
    ⟨a v, mem_integralAdeles.mp ha v⟩
  have hw : w ∈ I.pi t := fun v hv ↦
    hn v ((mem_maximalIdeal_pow_iff v).mpr (hav v (hI.mem_toFinset.mpr hv)))
  have heq : integralEmbedding (R := R) (K := K) w = a := by
    apply RestrictedProduct.ext
    intro v
    exact integralEmbedding_apply w v
  rw [← heq]
  exact hIt hw

/-- **A finite adele whose multiples by `K` are all integral is zero**: if `x z` is an integral
finite adele for every `x ∈ K`, then `z = 0`. -/
theorem eq_zero_of_forall_algebraMap_mul_mem_integralAdeles {z : FiniteAdeleRing R K}
    (hz : ∀ x : K, algebraMap K (FiniteAdeleRing R K) x * z ∈ integralAdeles R K) : z = 0 := by
  -- `z` lies in every neighbourhood `r Ô` of `0`, `r ∈ R` nonzero
  refine pure_le_nhds_iff.mp (Filter.le_def.mpr fun U hU ↦ Filter.mem_pure.mpr ?_)
  -- `U` contains the integral adeles that are divisible by `∏_{v ∈ I} v ^ n v`
  obtain ⟨I, n, hIn⟩ := exists_finset_forall_mem_of_mem_nhds_zero hU
  have hN : ∏ v ∈ I, v.asIdeal ^ n v ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
    exact fun v _ ↦ pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact v.ne_bot)
  obtain ⟨r, hrN, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  have hrK : algebraMap R K r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr0
  -- `z = r * w` with `w = r⁻¹ z` integral
  set w := algebraMap K (FiniteAdeleRing R K) (algebraMap R K r)⁻¹ * z
  have hzw : z = algebraMap R (FiniteAdeleRing R K) r * w := by
    rw [IsScalarTower.algebraMap_apply R K, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hrK, map_one,
      one_mul]
  rw [hzw]
  refine hIn _ (mul_mem ((integralAdeles R K).algebraMap_mem r) (hz _)) fun v hv ↦ ?_
  have hrv : r ∈ v.asIdeal ^ n v := Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hv) hrN
  have hwv : Valued.v (w v) ≤ 1 := mem_integralAdeles.mp (hz _) v
  rw [mul_apply, IsScalarTower.algebraMap_apply R K, algebraMap_apply, map_mul,
    valuedAdicCompletion_eq_valuation', valuation_of_algebraMap]
  calc v.intValuation r * Valued.v (w v) ≤ v.intValuation r * 1 := by gcongr
    _ ≤ _ := by rw [mul_one]; exact (v.intValuation_le_pow_iff_mem r (n v)).mpr hrv

/-- **Strong approximation, neighbourhood form.** Every neighbourhood of a finite adele `a`
contains the diagonal image of some `x : K` that differs from `a` by an integral finite adele. -/
theorem exists_algebraMap_mem_and_sub_mem_integralAdeles (a : FiniteAdeleRing R K)
    {U : Set (FiniteAdeleRing R K)} (hU : U ∈ 𝓝 a) :
    ∃ x : K, algebraMap K (FiniteAdeleRing R K) x ∈ U ∧
      algebraMap K (FiniteAdeleRing R K) x - a ∈ integralAdeles R K := by
  -- translate to a neighbourhood of `0`, which contains a basic congruence neighbourhood
  have hU0 : (a + ·) ⁻¹' U ∈ 𝓝 (0 : FiniteAdeleRing R K) :=
    (continuous_const_add a).continuousAt.preimage_mem_nhds (by rwa [add_zero])
  obtain ⟨I, n, hIn⟩ := exists_finset_forall_mem_of_mem_nhds_zero hU0
  obtain ⟨x, hxI, hx⟩ := exists_forall_valued_sub_le_and_forall_valued_sub_le_one a I n
  have hint : algebraMap K (FiniteAdeleRing R K) x - a ∈ integralAdeles R K :=
    mem_integralAdeles.mpr fun v ↦ by
      rw [mem_adicCompletionIntegers, sub_apply, algebraMap_apply]
      exact hx v
  refine ⟨x, ?_, hint⟩
  have h := hIn _ hint (fun v hv ↦ by rw [sub_apply, algebraMap_apply]; exact hxI v hv)
  rwa [Set.mem_preimage, add_sub_cancel] at h

variable (R K) in
/-- **Strong approximation**: `K` is dense in the finite adele ring of `R`. -/
theorem denseRange_algebraMap : DenseRange (algebraMap K (FiniteAdeleRing R K)) := by
  intro a
  refine mem_closure_iff_nhds.mpr fun U hU ↦ ?_
  obtain ⟨x, hxU, -⟩ := exists_algebraMap_mem_and_sub_mem_integralAdeles a hU
  exact ⟨_, hxU, x, rfl⟩

variable (R K) in
/-- **Strong approximation for the `S`-integral finite adeles**: they are the closure of the
`S`-integers `S.integer K`. -/
theorem closure_image_algebraMap_integer (S : Set (HeightOneSpectrum R)) :
    closure (algebraMap K (FiniteAdeleRing R K) '' S.integer K) = sIntegralAdeles R K S := by
  refine subset_antisymm ((isClosed_sIntegralAdeles R K S).closure_subset_iff.mpr ?_)
    fun a ha ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (algebraMap_mem_sIntegralAdeles_iff S x).mpr hx
  refine mem_closure_iff_nhds.mpr fun U hU ↦ ?_
  obtain ⟨x, hxU, hx⟩ := exists_algebraMap_mem_and_sub_mem_integralAdeles a hU
  -- `x` differs from `a` by an integral finite adele, so it is integral outside `S`
  have hxS := add_mem (sIntegralAdeles_mono R K (Set.empty_subset S)
    ((sIntegralAdeles_empty R K).ge hx)) ha
  rw [sub_add_cancel, algebraMap_mem_sIntegralAdeles_iff] at hxS
  exact ⟨_, hxU, x, hxS, rfl⟩

variable (R K) in
/-- **Strong approximation for the integral finite adeles**: they are the closure of `R`. -/
theorem closure_range_algebraMap :
    closure (Set.range (algebraMap R (FiniteAdeleRing R K))) = integralAdeles R K := by
  have h : algebraMap K (FiniteAdeleRing R K) '' (∅ : Set (HeightOneSpectrum R)).integer K =
      Set.range (algebraMap R (FiniteAdeleRing R K)) := by
    ext a
    simp only [Set.mem_image, SetLike.mem_coe, Set.mem_integer_empty_iff, Set.mem_range,
      exists_exists_eq_and, ← IsScalarTower.algebraMap_apply]
  rw [← h, closure_image_algebraMap_integer, sIntegralAdeles_empty]

variable (R K) in
/-- `R` is dense in the integral finite adeles. -/
theorem denseRange_algebraMap_integralAdeles :
    DenseRange (algebraMap R (integralAdeles R K)) := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  simpa only [Function.comp_def, Subalgebra.coe_algebraMap] using (closure_range_algebraMap R K).ge

variable (R K) in
/-- The quotient `𝔸ᶠ / ∏_v 𝒪_v` of the finite adeles by the integral finite adeles, as an
`R`-module. -/
abbrev AdeleQuotient : Type _ :=
  FiniteAdeleRing R K ⧸ Subalgebra.toSubmodule (integralAdeles R K)

variable (R K) in
/-- **`K / R` is the quotient of the finite adeles by the integral finite adeles.** The diagonal
embedding of `K` induces an isomorphism of `R`-modules `K / R ≃ 𝔸ᶠ / ∏_v 𝒪_v`: it is surjective
by strong approximation, and injective because the integral finite adeles meet `K` in `R`. -/
noncomputable def quotientEquivQuotientIntegralAdeles :
    (K ⧸ (1 : Submodule R K)) ≃ₗ[R]
      AdeleQuotient R K :=
  let f : K →ₗ[R] FiniteAdeleRing R K ⧸ Subalgebra.toSubmodule (integralAdeles R K) :=
    (Subalgebra.toSubmodule (integralAdeles R K)).mkQ ∘ₗ
      (Algebra.linearMap K (FiniteAdeleRing R K)).restrictScalars R
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
    obtain ⟨x, -, hx⟩ := exists_algebraMap_mem_and_sub_mem_integralAdeles a Filter.univ_mem
    exact ⟨x, (Submodule.Quotient.eq _).mpr hx⟩
  have hker : LinearMap.ker f = 1 := by
    ext x
    simp [f, Submodule.mem_one]
  (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hf)

/-- The isomorphism `K / R ≃ 𝔸ᶠ / ∏_v 𝒪_v` sends the class of `x` to the class of its diagonal
image. -/
@[simp]
theorem quotientEquivQuotientIntegralAdeles_mk (x : K) :
    quotientEquivQuotientIntegralAdeles R K (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (algebraMap K (FiniteAdeleRing R K) x) := by
  simp only [quotientEquivQuotientIntegralAdeles, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ x

end FiniteAdeleRing

end IsDedekindDomain
