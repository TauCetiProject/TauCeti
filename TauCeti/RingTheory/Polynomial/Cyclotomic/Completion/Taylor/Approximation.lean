/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Joint
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Adjugate

/-!
# Approximation by locally glued Taylor families

A system of gluing equations for families of power series at the roots of unity is often local: over
certain rings `B_i`, the *places*, it says that some of the components of a family, after a change
of coefficients, are the Taylor expansions of one element of the full cyclotomic completion of
`B_i[q]`. This file shows that to finite precision there is no obstruction to solving such equations
besides the local ones.

Let `A_m` be a ring for every order `m ≥ 1`, and give the coefficient of `X ^ k` in order `m` of a
family in `∏_m A_m⟦X⟧` the weight `m (k + 1)`. The place `i` sees the orders in a set `S_i`, through
ring homomorphisms `u_{i,m} : A_m → B_i[X]/(Φ_m)`. Suppose that for every `m` and `n ≠ 0` elements
of the rings `B_i[X]/(Φ_m)`, for all places `i` that see `m`, can be approximated modulo `n` by one
element of `A_m`. If a family satisfies the local equations up to weight `N`, then it agrees up to
weight `N` with a family that satisfies them
(`TauCeti.CycloCompletion.exists_sub_mem_weightIdeal_forall_taylorAt_eq`). The rings `B_i` and the
sets `S_i` are arbitrary.

The proof is by successive approximation, in which the family and the elements of the completions
are corrected together. An error of weight at least `N` becomes, after multiplication by the
positive integer `δ_{N+1} = |det M_{N+1}|`, the Taylor family of an element of the factorial ideal of
level `N`, up to weight `N + 1`. This integer depends neither on the place nor on the coefficients.
So to go from precision `N` to `N + 1` it is enough to correct the error of the family modulo
`δ_{N+1}`.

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

variable {ι : Type*} {A : ℕ+ → Type*} [∀ m, CommRing (A m)] {B : ι → Type*} [∀ i, CommRing (B i)]
  {S : ι → Set ℕ+} (u : ∀ i, ∀ m ∈ S i, A m →+* AdjoinRoot (cyclotomic (m : ℕ) (B i)))

/-- The gluing error of a family `f` and of elements `x i` of the completions: at the place `i`, and
at the orders in `S i`, the difference between the image of `f` and the Taylor expansion of
`x i`. -/
private noncomputable def gluingError :
    ((∀ m, PowerSeries (A m)) × ∀ i, CycloCompletion (B i) {n | 0 < n}) →+
      ∀ i, ∀ m : S i, PowerSeries (AdjoinRoot (cyclotomic ((m : ℕ+) : ℕ) (B i))) :=
  AddMonoidHom.mk' (fun p i m ↦ PowerSeries.map (u i m m.property) (p.1 m) -
      taylorAt (m : ℕ+).pos _ (aeval_root_cyclotomic (B i) (B i) _) (p.2 i))
    fun p q ↦ funext fun i ↦ funext fun m ↦ by simp [add_sub_add_comm]

private theorem gluingError_apply
    (p : (∀ m, PowerSeries (A m)) × ∀ i, CycloCompletion (B i) {n | 0 < n}) (i : ι) (m : S i) :
    gluingError u p i m = PowerSeries.map (u i m m.property) (p.1 m) -
      taylorAt (m : ℕ+).pos _ (aeval_root_cyclotomic (B i) (B i) _) (p.2 i) :=
  (rfl)

variable (B S) in
/-- The errors whose coefficients of weight less than `N` vanish. -/
private def errorFiltration (N : ℕ) :
    Submodule ℤ (∀ i, ∀ m : S i, PowerSeries (AdjoinRoot (cyclotomic ((m : ℕ+) : ℕ) (B i)))) where
  carrier := {z | ∀ i (m : S i) k, ((m : ℕ+) : ℕ) * (k + 1) < N → PowerSeries.coeff k (z i m) = 0}
  zero_mem' i m k _ := map_zero _
  add_mem' hy hz i m k hk := by simp [hy i m k hk, hz i m k hk]
  smul_mem' c z hz i m k hk := by simp [hz i m k hk]

private theorem mem_errorFiltration {N : ℕ}
    {z : ∀ i, ∀ m : S i, PowerSeries (AdjoinRoot (cyclotomic ((m : ℕ+) : ℕ) (B i)))} :
    z ∈ errorFiltration B S N ↔
      ∀ i (m : S i) k, ((m : ℕ+) : ℕ) * (k + 1) < N → PowerSeries.coeff k (z i m) = 0 :=
  Iff.rfl

variable (A B) in
/-- The families of weight at least `N`, with elements of the factorial ideals of level `N`. -/
private noncomputable def sourceFiltration (N : ℕ) :
    Submodule ℤ ((∀ m, PowerSeries (A m)) × ∀ i, CycloCompletion (B i) {n | 0 < n}) :=
  ((PowerSeries.weightIdeal A N).restrictScalars ℤ).prod
    (.pi Set.univ fun i ↦ (factorialIdeal (B i) N).restrictScalars ℤ)

private theorem mem_sourceFiltration {N : ℕ}
    {p : (∀ m, PowerSeries (A m)) × ∀ i, CycloCompletion (B i) {n | 0 < n}} :
    p ∈ sourceFiltration A B N ↔
      p.1 ∈ PowerSeries.weightIdeal A N ∧ ∀ i, p.2 i ∈ factorialIdeal (B i) N := by
  simp [sourceFiltration, Submodule.mem_prod]

private theorem isCompleteFiltration_sourceFiltration :
    IsCompleteFiltration (sourceFiltration A B) :=
  (PowerSeries.isCompleteFiltration_weightIdeal.restrictScalars ℤ).prod <|
    .pi fun i ↦ (isCompleteFiltration_factorialIdeal (B i)).restrictScalars ℤ

/-- The Taylor expansions of an element of the factorial ideal of level `N` have weight at least
`N`. -/
private theorem coeff_taylorAt_eq_zero {R : Type*} [CommRing R] {N : ℕ}
    {x : CycloCompletion R {n | 0 < n}} (hx : x ∈ factorialIdeal R N) {m : ℕ+} {k : ℕ}
    (hk : (m : ℕ) * (k + 1) < N) :
    PowerSeries.coeff k (taylorAt m.pos _ (aeval_root_cyclotomic R R m) x) = 0 := by
  have h := iota_mem_weightIdeal hx
  rw [iota_eq_multiplicativeCoordinates, multiplicativeCoordinates_mem_weightIdeal_iff] at h
  exact PowerSeries.mem_weightIdeal_iff_coeff_eq_zero.1 h m k hk

private theorem gluingError_mem_errorFiltration {N : ℕ}
    {p : (∀ m, PowerSeries (A m)) × ∀ i, CycloCompletion (B i) {n | 0 < n}}
    (hp : p ∈ sourceFiltration A B N) : gluingError u p ∈ errorFiltration B S N := by
  obtain ⟨h1, h2⟩ := mem_sourceFiltration.1 hp
  refine mem_errorFiltration.2 fun i m k hk ↦ ?_
  rw [gluingError_apply, map_sub, PowerSeries.coeff_map,
    PowerSeries.mem_weightIdeal_iff_coeff_eq_zero.1 h1 m k hk, map_zero,
    coeff_taylorAt_eq_zero (h2 i) hk, sub_zero]

/-- **The approximation step.** An error of weight at least `N` is, up to weight `N + 1`, the error
of a family of weight at least `N` and of elements of the factorial ideals of level `N`. -/
private theorem exists_mem_sourceFiltration_sub_mem
    (hu : ∀ (m : ℕ+) (n : ℕ), n ≠ 0 → ∀ z : ∀ i, AdjoinRoot (cyclotomic (m : ℕ) (B i)),
      ∃ a : A m, ∀ i (h : m ∈ S i), (n : AdjoinRoot (cyclotomic (m : ℕ) (B i))) ∣ z i - u i m h a)
    {N : ℕ} {z : ∀ i, ∀ m : S i, PowerSeries (AdjoinRoot (cyclotomic ((m : ℕ+) : ℕ) (B i)))}
    (hz : z ∈ errorFiltration B S N) :
    ∃ p ∈ sourceFiltration A B N, z - gluingError u p ∈ errorFiltration B S (N + 1) := by
  classical
  -- Approximate the coefficients of `z` separately, modulo `δ_{N+1}`.
  choose a ha using fun (m : ℕ+) (k : ℕ) ↦ hu m _ (taylorAbsDet_pos (N + 1)).ne' fun i ↦
    if h : m ∈ S i then PowerSeries.coeff k (z i ⟨m, h⟩) else 0
  choose t ht using ha
  -- The quotients by `δ_{N+1}` form at each place a family of weight at least `N`.
  let T (i : ι) : TaylorProduct (B i) := fun m ↦ .mk fun k ↦
    if h : m ∈ S i ∧ ¬(m : ℕ) * (k + 1) < N then t m k i h.1 else 0
  have hT (i : ι) : T i ∈ weightIdeal (B i) N :=
    PowerSeries.mem_weightIdeal_iff_coeff_eq_zero.2 fun m k hk ↦ by simp [T, hk]
  choose y hyN hy using fun i ↦
    exists_mem_factorialIdeal_taylorAbsDet_mul_sub_iota_mem_weightIdeal
      ((multiplicativeCoordinates_mem_weightIdeal_iff (x := T i)).2 (hT i))
  refine ⟨(fun m ↦ .mk fun k ↦ if (m : ℕ) * (k + 1) < N then 0 else a m k, -y),
    mem_sourceFiltration.2 ⟨PowerSeries.mem_weightIdeal_iff_coeff_eq_zero.2
      fun m k hk ↦ by simp [hk], fun i ↦ neg_mem (hyN i)⟩,
    mem_errorFiltration.2 fun i m k hk ↦ ?_⟩
  have h := hy i
  rw [iota_eq_multiplicativeCoordinates, ← map_natCast (multiplicativeCoordinates (B i)),
    ← map_mul, ← map_sub, multiplicativeCoordinates_mem_weightIdeal_iff] at h
  have h := PowerSeries.mem_weightIdeal_iff_coeff_eq_zero.1 h m k hk
  rw [Pi.sub_apply, Pi.mul_apply, Pi.natCast_apply, map_sub, ← nsmul_eq_mul, map_nsmul,
    nsmul_eq_mul, PowerSeries.coeff_mk] at h
  rw [Pi.sub_apply, Pi.sub_apply, gluingError_apply, map_sub, map_sub, PowerSeries.coeff_map,
    PowerSeries.coeff_mk]
  dsimp only
  rw [Pi.neg_apply, map_neg, map_neg, sub_neg_eq_add, ← sub_sub]
  refine Eq.trans (congrArg (· - _) ?_) h
  split_ifs with hkN h' h'
  · exact absurd hkN h'.2
  · simp [mem_errorFiltration.1 hz i m k hkN]
  · simpa [m.property] using ht m k i m.property
  · exact absurd ⟨m.property, hkN⟩ h'

/-- **The approximation theorem.** For every order `m` let `A m` be a ring, and let the place `i`
see the orders in `S i`, through ring homomorphisms `u i m : A m →+* (B i)[X]/(Φ_m)`. Assume that
for every order `m` and `n ≠ 0`, elements of the rings `(B i)[X]/(Φ_m)` can be approximated modulo
`n` by one element of `A m`, at all places that see `m`.

If at every place the components of a family `f` agree up to weight `N` with the Taylor expansions
of an element of the full cyclotomic completion, then `f` agrees up to weight `N` with a family `g`
whose components at every place are the Taylor expansions of such an element. -/
theorem exists_sub_mem_weightIdeal_forall_taylorAt_eq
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
  choose x hx using hf
  have he : gluingError u (f, x) ∈ errorFiltration B S (0 + N) :=
    mem_errorFiltration.2 fun i m k hk ↦ by
      rw [gluingError_apply, map_sub, PowerSeries.coeff_map,
        hx i m m.property k (by simpa using hk), sub_self]
  -- The error is the error of a family of weight at least `N`, which can be subtracted.
  obtain ⟨p, hp, hpe⟩ := (isCompleteFiltration_sourceFiltration.comp_add_right N).surjOn
    (G := fun n ↦ errorFiltration B S (n + N))
    (fun z hz ↦ funext fun i ↦ funext fun m ↦ PowerSeries.ext fun k ↦
      mem_errorFiltration.1 (hz ((m : ℕ+) * (k + 1) + 1)) i m k (by omega))
    (gluingError u).toIntLinearMap (fun _ _ ↦ gluingError_mem_errorFiltration u)
    (fun n z hz ↦ by
      rw [Nat.add_right_comm]
      exact exists_mem_sourceFiltration_sub_mem u hu hz) he
  rw [AddMonoidHom.coe_toIntLinearMap] at hpe
  have hp1 := (mem_sourceFiltration.1 hp).1
  rw [zero_add] at hp1
  refine ⟨f - p.1, by simpa using hp1, fun i ↦ ⟨x i - p.2 i, fun m h ↦ ?_⟩⟩
  have h0 := congr($hpe i ⟨m, h⟩)
  rw [gluingError_apply, gluingError_apply] at h0
  rw [map_sub, Pi.sub_apply, map_sub]
  linear_combination h0

end TauCeti.CycloCompletion
