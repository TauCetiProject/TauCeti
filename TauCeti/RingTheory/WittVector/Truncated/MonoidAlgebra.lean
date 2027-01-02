/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.RingTheory.WittVector.Truncated.Teichmuller

import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Identities
import TauCeti.RingTheory.DeltaRing.WittVector
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# Truncated Witt vectors of a monoid algebra

Let `S` be a commutative ring, `M` a commutative additive monoid and `n` a length. The ring map
`Wₙ(S)[M] → Wₙ(S[M])` which is the coefficient map on `Wₙ(S)` and sends the monomial of exponent
`m` to its Teichmüller representative compares the monoid algebra over `Wₙ(S)` with the truncated
Witt vectors of the monoid algebra over `S`. It is usually not surjective: for `M = ℕ` and `S ≠ 0`
the element `V[T]` of `W₂(S[T])` is not in its range. The analogue for full Witt vectors is
`RingHom.addMonoidAlgebraToWittVector`.

For `x = ∑ xₘ m` whose coefficients all lie in `Vⁱ`, the coordinate `i` of the image of `x` is
`∑ xₘ,ᵢ (pⁱ m)`. This gives injectivity when multiplication by `p` is injective on `M`, with no
hypothesis on the `p`-torsion of `S`. The condition on `M` is needed when `n ≥ 2` and `S ≠ 0`: if
`p • m = p • m'` and `m ≠ m'`, then `V(1) · (m - m')` is not zero but its image is
`V([p • m] - [p • m']) = 0`.

In the other direction `Vⁱ[s · pᵏ m] = Vⁱ[s] · [pᵏ⁻ⁱ m]` for `i ≤ k`, and such elements generate
`Wₙ(S[pᵏ M])` additively when `n ≤ k + 1`. So the range contains `Wₙ(S[pᵏ M])` for `n ≤ k + 1`.

## Main definitions

* `TruncatedWittVector.monoidAlgebraHom`: the comparison map `Wₙ(S)[M] → Wₙ(S[M])`.
* `TruncatedWittVector.monoidAlgebraNsmulLift`: the inclusion of `Wₙ(S[pᵏ M])` in `Wₙ(S)[M]`, for
  `n ≤ k + 1` and `p` injective on `M`.
* `TruncatedWittVector.monoidAlgebraEquiv`: the comparison is an isomorphism when multiplication
  by `p` is bijective on `M`.

## Main results

* `TruncatedWittVector.monoidAlgebraHom_injective`: injectivity.
* `TruncatedWittVector.map_mapDomainRingHom_mem_range_monoidAlgebraHom`: the range contains
  `Wₙ(S[pᵏ M])` when `n ≤ k + 1`.
* `TruncatedWittVector.monoidAlgebraNsmulLift_injective`: the map `Wₙ(S[pᵏ M]) → Wₙ(S)[M]` is
  injective.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128
  (2018), Lemma 9.8, https://arxiv.org/abs/1602.03148v3
-/

public section

noncomputable section

namespace TruncatedWittVector

open AddMonoidAlgebra

variable (p : ℕ) [Fact p.Prime] (n : ℕ)
variable (S M : Type*) [CommRing S] [AddCommMonoid M]

/-- The comparison map `Wₙ(S)[M] → Wₙ(S[M])`: the coefficient map on `Wₙ(S)`, and the Teichmüller
representative on monomials. -/
def monoidAlgebraHom :
    AddMonoidAlgebra (TruncatedWittVector p n S) M →+*
      TruncatedWittVector p n (AddMonoidAlgebra S M) :=
  liftNCRingHom (map n singleZeroRingHom) ((teichmuller p n).comp (AddMonoidAlgebra.of S M))
    fun _ _ ↦ Commute.all _ _

variable {S M}

/-- The comparison map on a monomial. -/
@[simp]
theorem monoidAlgebraHom_single (m : M) (w : TruncatedWittVector p n S) :
    monoidAlgebraHom p n S M (single m w) =
      map n singleZeroRingHom w * teichmuller p n (single m 1) := by
  simp [monoidAlgebraHom]

/-- The comparison map sends a monomial with Teichmüller coefficient to the Teichmüller
representative of the monomial. -/
theorem monoidAlgebraHom_single_teichmuller (m : M) (s : S) :
    monoidAlgebraHom p n S M (single m (teichmuller p n s)) = teichmuller p n (single m s) := by
  rw [monoidAlgebraHom_single, map_teichmuller, ← map_mul]
  simp [single_mul_single]

/-- The comparison map is natural in the coefficient ring. -/
theorem map_mapRingHom_monoidAlgebraHom {T : Type*} [CommRing T] (f : S →+* T)
    (x : AddMonoidAlgebra (TruncatedWittVector p n S) M) :
    map n (mapRingHom M f) (monoidAlgebraHom p n S M x) =
      monoidAlgebraHom p n T M (mapRingHom M (map n f) x) := by
  have h : (mapRingHom M f).comp singleZeroRingHom = singleZeroRingHom.comp f := by
    ext; simp
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m w =>
    rw [mapRingHom_single, monoidAlgebraHom_single, monoidAlgebraHom_single, map_mul,
      map_teichmuller, ← RingHom.comp_apply, ← map_comp, h, map_comp, RingHom.comp_apply]
    simp

/-- The comparison map is natural in the exponent monoid. -/
theorem map_mapDomainRingHom_monoidAlgebraHom {N : Type*} [AddCommMonoid N] (f : M →+ N)
    (x : AddMonoidAlgebra (TruncatedWittVector p n S) M) :
    map n (mapDomainRingHom S f) (monoidAlgebraHom p n S M x) =
      monoidAlgebraHom p n S N (mapDomainRingHom _ f x) := by
  have h : (mapDomainRingHom S f).comp singleZeroRingHom = singleZeroRingHom := by
    ext; simp
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m w =>
    rw [mapDomainRingHom_apply, mapDomain_single, monoidAlgebraHom_single,
      monoidAlgebraHom_single, map_mul, map_teichmuller, ← RingHom.comp_apply, ← map_comp, h]
    simp

/-- The comparison map is compatible with truncation. -/
theorem truncate_monoidAlgebraHom {m : ℕ} (h : n ≤ m)
    (x : AddMonoidAlgebra (TruncatedWittVector p m S) M) :
    truncate h (monoidAlgebraHom p m S M x) =
      monoidAlgebraHom p n S M (mapRingHom M (truncate h) x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m w => simp [← map_truncate]

variable {p n}

/-- Iterates of the Verschiebung are additive. -/
private theorem iterate_verschiebung_sum {R ι : Type*} [CommRing R] (s : Finset ι)
    (y : ι → WittVector p R) (i : ℕ) :
    WittVector.verschiebung^[i] (∑ m ∈ s, y m) = ∑ m ∈ s, WittVector.verschiebung^[i] (y m) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', ih, map_sum]

/-- Vectors of the form `Vⁱ z` with `n ≤ i` vanish at length `n`. -/
private theorem truncate_iterate_verschiebung_eq_zero {R : Type*} [CommRing R] {i : ℕ} (hi : n ≤ i)
    (z : WittVector p R) : WittVector.truncate n (WittVector.verschiebung^[i] z) = 0 := by
  ext j
  rw [WittVector.coeff_truncate, WittVector.iterate_verschiebung_coeff_eq_zero _ (by lia),
    coeff_zero]

/-- Iterates of the Witt vector Frobenius raise Teichmüller representatives to powers of `p`, over
any commutative ring. -/
private theorem iterate_frobenius_teichmuller {R : Type*} [CommRing R] (r : R) (i : ℕ) :
    WittVector.frobenius^[i] (WittVector.teichmuller p r) = WittVector.teichmuller p r ^ p ^ i := by
  have h (r : R) : WittVector.frobenius (WittVector.teichmuller p r) =
      WittVector.teichmuller p r ^ p := by
    simpa [TauCeti.frobenius_wittVector, sub_eq_zero] using
      TauCeti.DeltaRing.frobenius_sub_pow (p := p) (WittVector.teichmuller p r)
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih, map_pow, h, ← pow_mul, ← pow_succ']

/-- The projection formula `Vⁱ(v) · [m] = Vⁱ(v · [pⁱ m])` in the Witt vectors of a monoid
algebra. -/
private theorem iterate_verschiebung_mul_teichmuller_single (v : WittVector p S) (m : M) (i : ℕ) :
    WittVector.map singleZeroRingHom (WittVector.verschiebung^[i] v) *
        WittVector.teichmuller p (single m (1 : S)) =
      WittVector.verschiebung^[i] (WittVector.map singleZeroRingHom v *
        WittVector.teichmuller p (single (p ^ i • m) (1 : S))) := by
  rw [WittVector.map_iterate_verschiebung, WittVector.iterate_verschiebung_mul_left,
    iterate_frobenius_teichmuller, ← map_pow, single_pow, one_pow]

/-- If all coefficients of `x` have vanishing coordinates below `i`, then coordinate `i` of the
image of `x` is obtained from the coordinates `i` of the coefficients by multiplying exponents
by `pⁱ`. -/
theorem coeff_monoidAlgebraHom {x : AddMonoidAlgebra (TruncatedWittVector p n S) M} (i : Fin n)
    (hx : ∀ m, ∀ j < i, (x.coeff m).coeff j = 0) :
    (monoidAlgebraHom p n S M x).coeff i =
      ∑ m ∈ x.coeff.support, single (p ^ i.val • m) ((x.coeff m).coeff i) := by
  classical
  let y (m : M) : WittVector p (AddMonoidAlgebra S M) :=
    WittVector.map singleZeroRingHom ((x.coeff m).out.shift i) *
      WittVector.teichmuller p (single (p ^ i.val • m) (1 : S))
  have hy (m : M) : monoidAlgebraHom p n S M (single m (x.coeff m)) =
      WittVector.truncate n (WittVector.verschiebung^[i.val] (y m)) := by
    have hout : ∀ j < i.val, (x.coeff m).out.coeff j = 0 := fun j hj ↦ by
      simpa using (coeff_out (x.coeff m) ⟨j, hj.trans i.isLt⟩).trans (hx m _ hj)
    rw [← iterate_verschiebung_mul_teichmuller_single, ← WittVector.eq_iterate_verschiebung hout,
      map_mul, ← map_wittVector_truncate, wittVector_truncate_out,
      wittVector_truncate_teichmuller, monoidAlgebraHom_single]
  have hsum : monoidAlgebraHom p n S M x =
      WittVector.truncate n (WittVector.verschiebung^[i.val] (∑ m ∈ x.coeff.support, y m)) := by
    conv_lhs => rw [← sum_coeff_single x, Finsupp.sum, map_sum]
    simp_rw [hy, iterate_verschiebung_sum, map_sum]
  rw [hsum, WittVector.coeff_truncate]
  have h0 := WittVector.iterate_verschiebung_coeff (∑ m ∈ x.coeff.support, y m) i 0
  rw [zero_add] at h0
  rw [h0, ← WittVector.constantCoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [y, WittVector.shift_coeff, WittVector.mul_coeff_zero, single_mul_single, coeff_out]

/-- If multiplication by `p` is injective on `M` and the image of `x` has vanishing coordinates
below `i`, then so do all coefficients of `x`. -/
theorem coeff_coeff_eq_zero_of_coeff_monoidAlgebraHom_eq_zero
    (hM : Function.Injective fun m : M ↦ p • m)
    {x : AddMonoidAlgebra (TruncatedWittVector p n S) M} {i : ℕ}
    (hx : ∀ j : Fin n, j.val < i → (monoidAlgebraHom p n S M x).coeff j = 0) (m : M)
    (j : Fin n) (hj : j.val < i) : (x.coeff m).coeff j = 0 := by
  classical
  induction i generalizing m j with
  | zero => simp at hj
  | succ i ih =>
    have ih' := ih fun j hj ↦ hx j (hj.trans i.lt_succ_self)
    obtain hj | rfl := (Nat.lt_succ_iff.mp hj).lt_or_eq
    · exact ih' m j hj
    have h := hx j hj
    rw [coeff_monoidAlgebraHom j fun m k hk ↦ ih' m k hk] at h
    have hinj : Function.Injective fun m : M ↦ p ^ j.val • m := by
      rw [← smul_iterate]
      exact hM.iterate j.val
    by_cases hm : m ∈ x.coeff.support
    · have h' := congrArg (fun y : AddMonoidAlgebra S M ↦ y.coeff (p ^ j.val • m)) h
      simpa [coeff_sum, coeff_single, Finsupp.single_apply, hinj.eq_iff, hm] using h'
    · simp [Finsupp.notMem_support_iff.mp hm]

variable (p n)

/-- If multiplication by `p` is injective on `M`, then the comparison map `Wₙ(S)[M] → Wₙ(S[M])` is
injective, for every commutative ring `S`. -/
theorem monoidAlgebraHom_injective (hM : Function.Injective fun m : M ↦ p • m) :
    Function.Injective (monoidAlgebraHom p n S M) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  ext m j
  simpa using coeff_coeff_eq_zero_of_coeff_monoidAlgebraHom_eq_zero hM (i := n)
    (fun j _ ↦ by simp [hx]) m j j.isLt

variable {p n}

/-- `Vⁱ[s · pᵏ m]` lies in the range of the comparison map when `n ≤ k + 1`. -/
private theorem truncate_iterate_verschiebung_teichmuller_mem_range {k : ℕ} (hk : n ≤ k + 1)
    (i : ℕ) (m : M) (s : S) :
    WittVector.truncate n (WittVector.verschiebung^[i]
      (WittVector.teichmuller p (single (p ^ k • m) s))) ∈ (monoidAlgebraHom p n S M).range := by
  obtain hi | hi := le_or_gt n i
  · rw [truncate_iterate_verschiebung_eq_zero hi]
    exact zero_mem _
  · refine ⟨single (p ^ (k - i) • m) (WittVector.truncate n
      (WittVector.verschiebung^[i] (WittVector.teichmuller p s))), ?_⟩
    rw [monoidAlgebraHom_single, map_wittVector_truncate, ← wittVector_truncate_teichmuller,
      ← map_mul, iterate_verschiebung_mul_teichmuller_single, WittVector.map_teichmuller,
      ← map_mul, smul_smul, ← pow_add, Nat.add_sub_cancel' (by lia : i ≤ k)]
    simp [single_mul_single]

/-- The range of the comparison map contains the truncated Witt vectors of the subring
`S[pᵏ M]`, the image of the endomorphism `m ↦ pᵏ m` of `S[M]`, as soon as `n ≤ k + 1`. -/
theorem map_mapDomainRingHom_mem_range_monoidAlgebraHom {k : ℕ} (hk : n ≤ k + 1)
    (x : TruncatedWittVector p n (AddMonoidAlgebra S M)) :
    map n (mapDomainRingHom S (nsmulAddMonoidHom (α := M) (p ^ k))) x ∈
      (monoidAlgebraHom p n S M).range := by
  classical
  set f := mapDomainRingHom S (nsmulAddMonoidHom (α := M) (p ^ k)) with hf
  suffices h : ∀ j i : ℕ, n ≤ i + j → ∀ z : WittVector p (AddMonoidAlgebra S M),
      WittVector.truncate n (WittVector.verschiebung^[i] (WittVector.map f z)) ∈
        (monoidAlgebraHom p n S M).range by
    obtain ⟨z, rfl⟩ := WittVector.truncate_surjective (p := p) n _ x
    simpa using h n 0 (by simp) z
  intro j
  induction j with
  | zero =>
    intro i hi z
    rw [truncate_iterate_verschiebung_eq_zero (by lia)]
    exact zero_mem _
  | succ j ih =>
    intro i hi z
    let u : WittVector p (AddMonoidAlgebra S M) :=
      ∑ m ∈ (z.coeff 0).coeff.support, WittVector.teichmuller p (single m ((z.coeff 0).coeff m))
    have hu : (z - u).coeff 0 = 0 := by
      rw [← WittVector.constantCoeff_apply, map_sub, map_sum, sub_eq_zero]
      simpa [Finsupp.sum] using (sum_coeff_single (z.coeff 0)).symm
    have hz : z = u + WittVector.verschiebung ((z - u).shift 1) := by
      have h := WittVector.eq_iterate_verschiebung (x := z - u) (n := 1)
        fun i hi ↦ by rwa [Nat.lt_one_iff.mp hi]
      rw [Function.iterate_one] at h
      rw [← h, add_sub_cancel]
    rw [hz, map_add, iterate_map_add, map_add, WittVector.map_verschiebung,
      ← Function.iterate_succ_apply]
    refine add_mem ?_ (ih (i + 1) (by lia) _)
    simp_rw [u, map_sum, iterate_verschiebung_sum, map_sum]
    refine sum_mem fun m _ ↦ ?_
    simpa [hf] using truncate_iterate_verschiebung_teichmuller_mem_range hk i m _

/-- A truncated Witt vector all of whose coordinates lie in the subring `S[pᵏ M]` of `S[M]` is in
the range of the comparison map, as soon as `n ≤ k + 1`. -/
theorem mem_range_monoidAlgebraHom_of_forall_coeff_mem_range {k : ℕ} (hk : n ≤ k + 1)
    {x : TruncatedWittVector p n (AddMonoidAlgebra S M)}
    (hx : ∀ i, x.coeff i ∈ (mapDomainRingHom S (nsmulAddMonoidHom (α := M) (p ^ k))).range) :
    x ∈ (monoidAlgebraHom p n S M).range := by
  choose y hy using hx
  convert map_mapDomainRingHom_mem_range_monoidAlgebraHom hk (mk p y)
  ext1 i
  rw [map_coeff, coeff_mk, hy]

/-- The comparison map is a bijection onto its range when multiplication by `p` is injective. -/
private theorem bijective_rangeRestrict_monoidAlgebraHom
    (hM : Function.Injective fun m : M ↦ p • m) :
    Function.Bijective (monoidAlgebraHom p n S M).rangeRestrict :=
  ⟨fun _ _ h ↦ monoidAlgebraHom_injective p n hM (congrArg Subtype.val h),
    (monoidAlgebraHom p n S M).rangeRestrict_surjective⟩

section NsmulLift

variable (hM : Function.Injective fun m : M ↦ p • m) {k : ℕ} (hk : n ≤ k + 1)

/-- When multiplication by `p` is injective on `M` and `n ≤ k + 1`, the endomorphism of
`Wₙ(S[M])` induced by `m ↦ pᵏ m` factors through the comparison map, by this map
`Wₙ(S[M]) → Wₙ(S)[M]`. As `S[M] ≃ S[pᵏ M]`, it is the inclusion of `Wₙ(S[pᵏ M])` in
`Wₙ(S)[M]`. -/
def monoidAlgebraNsmulLift :
    TruncatedWittVector p n (AddMonoidAlgebra S M) →+*
      AddMonoidAlgebra (TruncatedWittVector p n S) M :=
  ((RingEquiv.ofBijective (monoidAlgebraHom p n S M).rangeRestrict
    (bijective_rangeRestrict_monoidAlgebraHom hM)).symm : _ →+* _).comp
    ((map n (mapDomainRingHom S (nsmulAddMonoidHom (α := M) (p ^ k)))).codRestrict _
      (map_mapDomainRingHom_mem_range_monoidAlgebraHom hk))

/-- The factorisation defining `TruncatedWittVector.monoidAlgebraNsmulLift`. -/
@[simp]
theorem monoidAlgebraHom_monoidAlgebraNsmulLift
    (x : TruncatedWittVector p n (AddMonoidAlgebra S M)) :
    monoidAlgebraHom p n S M (monoidAlgebraNsmulLift hM hk x) =
      map n (mapDomainRingHom S (nsmulAddMonoidHom (α := M) (p ^ k))) x :=
  congrArg Subtype.val (RingEquiv.apply_symm_apply
    (RingEquiv.ofBijective (monoidAlgebraHom p n S M).rangeRestrict
      (bijective_rangeRestrict_monoidAlgebraHom hM)) _)

/-- The map `Wₙ(S[M]) → Wₙ(S)[M]` through which `m ↦ pᵏ m` factors is injective. -/
theorem monoidAlgebraNsmulLift_injective :
    Function.Injective (monoidAlgebraNsmulLift (S := S) hM hk) := by
  have hinj : Function.Injective fun m : M ↦ p ^ k • m := by
    rw [← smul_iterate]
    exact hM.iterate k
  refine Function.Injective.of_comp (f := monoidAlgebraHom p n S M) fun x y hxy ↦ ?_
  simp only [Function.comp_apply, monoidAlgebraHom_monoidAlgebraNsmulLift] at hxy
  exact map_injective n _ (mapDomain_injective hinj) hxy

end NsmulLift

variable (p n S)

/-- If multiplication by `p` is surjective on `M`, then the comparison map `Wₙ(S)[M] → Wₙ(S[M])` is
surjective. -/
theorem monoidAlgebraHom_surjective (hM : Function.Surjective fun m : M ↦ p • m) :
    Function.Surjective (monoidAlgebraHom p n S M) := by
  have hsurj : Function.Surjective fun m : M ↦ p ^ n • m := by
    rw [← smul_iterate]
    exact hM.iterate n
  intro x
  obtain ⟨y, rfl⟩ := map_surjective (p := p) n (mapDomainRingHom S (nsmulAddMonoidHom (p ^ n)))
    (fun z ↦ by
      induction z using AddMonoidAlgebra.induction_linear with
      | zero => exact ⟨0, map_zero _⟩
      | add x y hx hy =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact ⟨a + b, map_add _ _ _⟩
      | single m s =>
        obtain ⟨m, rfl⟩ := hsurj m
        exact ⟨single m s, by simp⟩) x
  exact map_mapDomainRingHom_mem_range_monoidAlgebraHom (by lia) y

/-- If multiplication by `p` is bijective on `M`, then `Wₙ(S)[M] ≃ Wₙ(S[M])`, by the coefficient map
on `Wₙ(S)` and the Teichmüller representative on monomials. -/
def monoidAlgebraEquiv (hM : Function.Bijective fun m : M ↦ p • m) :
    AddMonoidAlgebra (TruncatedWittVector p n S) M ≃+*
      TruncatedWittVector p n (AddMonoidAlgebra S M) :=
  RingEquiv.ofBijective (monoidAlgebraHom p n S M)
    ⟨monoidAlgebraHom_injective p n hM.injective, monoidAlgebraHom_surjective p n S hM.surjective⟩

/-- The isomorphism `Wₙ(S)[M] ≃ Wₙ(S[M])` is the comparison map. -/
@[simp]
theorem monoidAlgebraEquiv_apply (hM : Function.Bijective fun m : M ↦ p • m)
    (x : AddMonoidAlgebra (TruncatedWittVector p n S) M) :
    monoidAlgebraEquiv p n S hM x = monoidAlgebraHom p n S M x := (rfl)

end TruncatedWittVector
