/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Joint
import Mathlib.Algebra.Divisibility.Prod
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Adjugate
import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# Approximation by locally glued Taylor families

A system of gluing equations for families of power series at the roots of unity is often local: over
certain rings `B_i`, the *places*, it says that some of the components of a family, after a change
of coefficients, are the Taylor expansions of one element of the full cyclotomic completion of
`B_i[q]`. This file shows that to finite precision there is no obstruction to solving such equations
besides the local ones.

Let `A_m` be a ring for every order `m ≥ 1`, and give the coefficient of `X ^ k` in order `m` of a
family in `∏_m A_m⟦X⟧` the weight `m (k + 1)`. The place `i` sees the orders in a set `S_i`, through
ring homomorphisms `u_{i,m} : A_m → B_i[X]/(Φ_m)`. Suppose that `B_i` is torsion-free, that some
element of the full cyclotomic completion of `B_i[q]` has the Taylor expansion `1` at the orders in
`S_i` and `0` at the others, and that for every `m` and `n ≠ 0` elements of the rings
`B_i[X]/(Φ_m)`, for all places `i` that see `m`, can be approximated modulo `n` by one element of
`A_m`. If a family satisfies the local equations up to weight `N`, then it agrees up to weight `N`
with a family that satisfies them
(`TauCeti.CycloCompletion.exists_sub_mem_weightIdeal_forall_taylorAt_eq`).

The proof is by successive approximation. The cokernel of the Taylor map at precision `N + 1` is
killed by the positive integer `δ_{N+1} = |det M_{N+1}|`, which depends neither on the place nor on
the coefficients. So to go from precision `N` to `N + 1` it is enough to correct the error, which
has weight at least `N`, modulo `δ_{N+1}`.

## Main results

* `TauCeti.CycloCompletion.exists_sub_mem_weightIdeal_forall_taylorAt_eq`: the approximation
  theorem.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), §5.1, (317)–(319), p. 63, for the integers `δ_N`. The approximation
  argument is not taken from there.
-/

public section

open Polynomial

namespace TauCeti.CycloCompletion

open TaylorProduct

section Filtered

variable {𝕜 M ι : Type*} [Ring 𝕜] [AddCommGroup M] [Module 𝕜 M] {W : ℕ → Submodule 𝕜 M}
  {B : ι → Type*} [∀ i, CommRing (B i)] {F : ∀ i, M →+ TaylorProduct (B i)}
  {ε : ∀ i, CycloCompletion (B i) {n | 0 < n}}

/-- **The approximation step.** Let `F i` be homomorphisms to the Taylor families over `B i`, whose
images are fixed by the Taylor families of idempotents `ε i`. If an element of `W N` can approximate
modulo any `n ≠ 0` every collection of families of weight at least `N` that are fixed by the `ε i`,
then an element which is glued to precision `N` can be corrected by an element of `W N` so that it
is glued to precision `N + 1`. -/
private theorem exists_sub_mem_forall_exists_succ (hε : ∀ i, ε i * ε i = ε i)
    (hεF : ∀ i f, iota _ (ε i) * F i f = F i f) {N : ℕ}
    (hdense : ∀ n : ℕ, n ≠ 0 → ∀ e : ∀ i, TaylorProduct (B i), (∀ i, e i ∈ weightIdeal _ N) →
      (∀ i, iota _ (ε i) * e i = e i) → ∃ a ∈ W N, ∀ i, (n : TaylorProduct (B i)) ∣ e i - F i a)
    {f : M} (hf : ∀ i, ∃ x, F i f - iota _ x ∈ weightIdeal _ N) :
    ∃ g, g - f ∈ W N ∧ ∀ i, ∃ x, F i g - iota _ x ∈ weightIdeal _ (N + 1) := by
  choose x hx using hf
  have he (i : ι) : iota _ (ε i) * (F i f - iota _ (x i)) = F i f - iota _ (ε i * x i) := by
    rw [mul_sub, hεF, map_mul]
  -- Approximate the errors `F i f - ι(ε i * x i)` modulo `δ_{N+1}`.
  obtain ⟨a, ha, h⟩ := hdense _ (taylorAbsDet_pos (N + 1)).ne'
    (fun i ↦ F i f - iota _ (ε i * x i)) (fun i ↦ he i ▸ Ideal.mul_mem_left _ _ (hx i))
    fun i ↦ by rw [mul_sub, hεF, ← map_mul, ← mul_assoc, hε]
  refine ⟨f - a, by simpa using ha, fun i ↦ ?_⟩
  -- The remaining error is a multiple of `δ_{N+1}`, so it is in the image modulo weight `N + 1`.
  obtain ⟨t, ht⟩ := h i
  obtain ⟨y, hy⟩ := exists_taylorAbsDet_mul_sub_iota_mem_weightIdeal (N + 1) t
  refine ⟨ε i * x i + y, ?_⟩
  convert hy using 1
  rw [← ht, map_sub, map_add]
  abel

/-- **The limit.** Under the hypotheses of the approximation step for all `N`, and for a complete
filtration `W`, an element which is glued to precision `N` is congruent modulo `W N` to one which is
glued. -/
private theorem exists_sub_mem_forall_mem_range_iota [∀ i, Module.IsTorsionFree ℤ (B i)]
    (hW : IsCompleteFiltration W) (hF : ∀ i N, ∀ f ∈ W N, F i f ∈ weightIdeal _ N)
    (hε : ∀ i, ε i * ε i = ε i) (hεF : ∀ i f, iota _ (ε i) * F i f = F i f)
    (hdense : ∀ N n : ℕ, n ≠ 0 → ∀ e : ∀ i, TaylorProduct (B i), (∀ i, e i ∈ weightIdeal _ N) →
      (∀ i, iota _ (ε i) * e i = e i) → ∃ a ∈ W N, ∀ i, (n : TaylorProduct (B i)) ∣ e i - F i a)
    {N : ℕ} {f : M} (hf : ∀ i, ∃ x, F i f - iota _ x ∈ weightIdeal _ N) :
    ∃ g, g - f ∈ W N ∧ ∀ i, F i g ∈ Set.range (iota (B i)) := by
  choose! s hs hs' using fun (n : ℕ) (g : M)
    (hg : ∀ i, ∃ x, F i g - iota _ x ∈ weightIdeal _ n) ↦
      exists_sub_mem_forall_exists_succ hε hεF (hdense n) hg
  let u : ℕ → M := fun n ↦ Nat.rec f (fun n g ↦ s (n + N) g) n
  have hu (n : ℕ) : ∀ i, ∃ x, F i (u n) - iota _ x ∈ weightIdeal _ (n + N) := by
    induction n with
    | zero => simpa [u] using hf
    | succ n ih =>
      rw [Nat.add_right_comm]
      exact hs' _ _ ih
  obtain ⟨g, hg⟩ := (hW.comp_add_right N).exists_limit u fun n ↦ hs _ _ (hu n)
  refine ⟨g, by simpa [u] using hg 0, fun i ↦
    mem_range_iota_iff_forall_exists_sub_mem.2 fun n ↦ ?_⟩
  obtain ⟨x, hx⟩ := hu n i
  refine ⟨x, PowerSeries.weightIdeal_antitone (Nat.le_add_right n N) ?_⟩
  convert add_mem (hF i _ _ (hg n)) hx using 1
  rw [map_sub, sub_add_sub_cancel]

end Filtered

variable {ι : Type*} {A : ℕ+ → Type*} [∀ m, CommRing (A m)] {B : ι → Type*} [∀ i, CommRing (B i)]
  {S : ι → Set ℕ+} (u : ∀ i, ∀ m ∈ S i, A m →+* AdjoinRoot (cyclotomic (m : ℕ) (B i)))

open scoped Classical in
/-- The image of a family at the place `i`, extended by zero to the orders which `i` does not see,
in the multiplicative coordinates. -/
private noncomputable def localImage (i : ι) :
    (∀ m, PowerSeries (A m)) →+ TaylorProduct (B i) :=
  (AddMonoidHom.ofClass (multiplicativeCoordinates (B i))).comp <|
    AddMonoidHom.mk' (fun f m ↦ if h : m ∈ S i then PowerSeries.map (u i m h) (f m) else 0)
      fun f g ↦ funext fun m ↦ by by_cases h : m ∈ S i <;> simp [h]

open scoped Classical in
private theorem localImage_apply (i : ι) (f : ∀ m, PowerSeries (A m)) :
    localImage u i f = multiplicativeCoordinates (B i)
      fun m ↦ if h : m ∈ S i then PowerSeries.map (u i m h) (f m) else 0 :=
  (rfl)

private theorem localImage_mem_weightIdeal {N : ℕ} {f : ∀ m, PowerSeries (A m)}
    (hf : f ∈ PowerSeries.weightIdeal A N) (i : ι) : localImage u i f ∈ weightIdeal (B i) N := by
  rw [localImage_apply, multiplicativeCoordinates_mem_weightIdeal_iff,
    PowerSeries.mem_weightIdeal_iff_coeff_eq_zero]
  intro m k hk
  split_ifs with h
  · rw [PowerSeries.coeff_map, PowerSeries.mem_weightIdeal_iff_coeff_eq_zero.1 hf m k hk, map_zero]
  · rw [map_zero]

/-- If `ε` has the Taylor expansion `1` at the orders in `S i` and `0` at the others, then
multiplication by its Taylor family fixes the family `e`, in the multiplicative coordinates, exactly
when `e` vanishes at all orders outside `S i`. -/
private theorem iota_mul_multiplicativeCoordinates {i : ι} {ε : CycloCompletion (B i) {n | 0 < n}}
    (h1 : ∀ m ∈ S i, taylorAt m.pos _ (aeval_root_cyclotomic (B i) (B i) m) ε = 1)
    (h0 : ∀ m ∉ S i, taylorAt m.pos _ (aeval_root_cyclotomic (B i) (B i) m) ε = 0)
    {e : TaylorProduct (B i)} :
    iota _ ε * multiplicativeCoordinates _ e = multiplicativeCoordinates _ e ↔
      ∀ m ∉ S i, e m = 0 := by
  rw [iota_eq_multiplicativeCoordinates, ← map_mul, EmbeddingLike.apply_eq_iff_eq, funext_iff]
  refine forall_congr' fun m ↦ ?_
  by_cases h : m ∈ S i
  · simp [h1 m h, h]
  · simp [h0 m h, h, eq_comm]

/-- If elements of the rings `(B i)[X]/(Φ_m)` can be approximated modulo `n` by one element of
`A m`, then families of weight at least `N` can be approximated modulo `n` by one family of weight
at least `N`. -/
private theorem exists_mem_weightIdeal_forall_dvd_sub_localImage {n : ℕ}
    (hu : ∀ (m : ℕ+) (z : ∀ i, AdjoinRoot (cyclotomic (m : ℕ) (B i))),
      ∃ a : A m, ∀ i (h : m ∈ S i), (n : AdjoinRoot (cyclotomic (m : ℕ) (B i))) ∣ z i - u i m h a)
    {N : ℕ} {e : ∀ i, TaylorProduct (B i)} (he : ∀ i, e i ∈ weightIdeal _ N)
    (he0 : ∀ i, ∀ m ∉ S i, e i m = 0) :
    ∃ a ∈ PowerSeries.weightIdeal A N, ∀ i, (n : TaylorProduct (B i)) ∣
      multiplicativeCoordinates _ (e i) - localImage u i a := by
  -- Approximate the coefficients separately.
  choose a ha using fun (m : ℕ+) (k : ℕ) ↦ hu m fun i ↦ PowerSeries.coeff k (e i m)
  refine ⟨fun m ↦ .mk fun k ↦ if (m : ℕ) * (k + 1) < N then 0 else a m k,
    PowerSeries.mem_weightIdeal_iff_coeff_eq_zero.2 fun m k hk ↦ by simp [hk], fun i ↦ ?_⟩
  rw [localImage_apply, ← map_sub, ← map_natCast (multiplicativeCoordinates (B i))]
  refine map_dvd _ (pi_dvd_iff.2 fun m ↦ ?_)
  rw [Pi.natCast_apply, ← map_natCast PowerSeries.C, PowerSeries.C_dvd_iff_dvd_coeff]
  intro k
  rw [Pi.sub_apply, map_sub]
  split_ifs with h
  · rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs with hk
    · simp [PowerSeries.mem_weightIdeal_iff_coeff_eq_zero.1 (he i) m k hk]
    · exact ha m k i h
  · simp [he0 i m h]

/-- **The approximation theorem.** For every order `m` let `A m` be a ring, and let the place `i`
see the orders in `S i`, through ring homomorphisms `u i m : A m →+* (B i)[X]/(Φ_m)` with `B i`
torsion-free. Assume that

* some element of the full cyclotomic completion of `(B i)[q]` has the Taylor expansion `1` at the
  orders in `S i`, and `0` at the others;
* for every order `m` and `n ≠ 0`, elements of the rings `(B i)[X]/(Φ_m)` can be approximated modulo
  `n` by one element of `A m`, at all places that see `m`.

If at every place the components of a family `f` agree up to weight `N` with the Taylor expansions
of an element of the full cyclotomic completion, then `f` agrees up to weight `N` with a family `g`
whose components at every place are the Taylor expansions of such an element. -/
theorem exists_sub_mem_weightIdeal_forall_taylorAt_eq [∀ i, Module.IsTorsionFree ℤ (B i)]
    (hS : ∀ i, ∃ ε : CycloCompletion (B i) {n | 0 < n}, ∀ m : ℕ+,
      (m ∈ S i → taylorAt m.pos _ (aeval_root_cyclotomic (B i) (B i) m) ε = 1) ∧
      (m ∉ S i → taylorAt m.pos _ (aeval_root_cyclotomic (B i) (B i) m) ε = 0))
    (hu : ∀ (m : ℕ+) (n : ℕ), n ≠ 0 → ∀ z : ∀ i, AdjoinRoot (cyclotomic (m : ℕ) (B i)),
      ∃ a : A m, ∀ i (h : m ∈ S i), (n : AdjoinRoot (cyclotomic (m : ℕ) (B i))) ∣ z i - u i m h a)
    {N : ℕ} {f : ∀ m, PowerSeries (A m)}
    (hf : ∀ i, ∃ x : CycloCompletion (B i) {n | 0 < n}, ∀ m (h : m ∈ S i) (k : ℕ),
      (m : ℕ) * (k + 1) < N → u i m h (PowerSeries.coeff k (f m)) =
        PowerSeries.coeff k (taylorAt m.pos _ (aeval_root_cyclotomic (B i) (B i) m) x)) :
    ∃ g, g - f ∈ PowerSeries.weightIdeal A N ∧
      ∀ i, ∃ x : CycloCompletion (B i) {n | 0 < n}, ∀ m (h : m ∈ S i),
        taylorAt m.pos _ (aeval_root_cyclotomic (B i) (B i) m) x =
          PowerSeries.map (u i m h) (g m) := by
  classical
  choose ε hε using hS
  have h1 (i : ι) := fun m ↦ (hε i m).1
  have h0 (i : ι) := fun m ↦ (hε i m).2
  have hf' (i : ι) : ∃ x, localImage u i f - iota _ x ∈ weightIdeal _ N := by
    obtain ⟨x, hx⟩ := hf i
    refine ⟨ε i * x, ?_⟩
    rw [localImage_apply, iota_eq_multiplicativeCoordinates, ← map_sub,
      multiplicativeCoordinates_mem_weightIdeal_iff, PowerSeries.mem_weightIdeal_iff_coeff_eq_zero]
    intro m k hk
    by_cases h : m ∈ S i
    · simp [h, h1 i m h, hx m h k hk]
    · simp [h, h0 i m h]
  obtain ⟨g, hgf, hg⟩ := exists_sub_mem_forall_mem_range_iota (ε := ε)
    PowerSeries.isCompleteFiltration_weightIdeal
    (fun i N f hf ↦ localImage_mem_weightIdeal u hf i)
    (fun i ↦ eq_of_forall_taylorAt_eq fun m ↦ by
      by_cases h : m ∈ S i
      · simp [h1 i m h]
      · simp [h0 i m h])
    (fun i f ↦ by
      rw [localImage_apply, iota_mul_multiplicativeCoordinates (h1 i) (h0 i)]
      exact fun m h ↦ dite_eq_right h)
    (fun N n hn e he hεe ↦ by
      choose e' he' using fun i ↦ (multiplicativeCoordinates (B i)).surjective (e i)
      obtain rfl : (fun i ↦ multiplicativeCoordinates (B i) (e' i)) = e := funext he'
      exact exists_mem_weightIdeal_forall_dvd_sub_localImage u (hu · n hn)
        (fun i ↦ multiplicativeCoordinates_mem_weightIdeal_iff.1 (he i))
        fun i ↦ (iota_mul_multiplicativeCoordinates (h1 i) (h0 i)).1 (hεe i))
    hf'
  refine ⟨g, hgf, fun i ↦ ?_⟩
  have h := hg i
  rw [localImage_apply, multiplicativeCoordinates_mem_range_iota_iff] at h
  obtain ⟨x, hx⟩ := h
  exact ⟨x, fun m h ↦ (hx m).trans (dite_eq_left h)⟩

end TauCeti.CycloCompletion
