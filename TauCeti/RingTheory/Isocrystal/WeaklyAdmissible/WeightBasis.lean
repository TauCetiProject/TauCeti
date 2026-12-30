/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.Basic
import TauCeti.LinearAlgebra.Basis.LinearMap
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.LinearMap.Semiconj
import TauCeti.RingTheory.Isocrystal.DecentBasis.Subquotient

/-!
# Weakly admissible filtrations from weights on an eigenbasis of an iterate

Let `L` be a field with an endomorphism `σ` and a `σ`-invariant valuation in `ℤᵐ⁰`, and let `Φ` be a
`σ`-semilinear map on a finite-dimensional `L`-vector space `N`. Let `e` be a basis on which some
iterate `Φ ^ r` with `r > 0` acts diagonally, by nonzero scalars `d j`. The additive valuation of
`d j`, divided by `r`, is the slope of `e j`. For every `m` the vectors `Φ ^ m (e j)` form a basis
of `N` too. Suppose that a filtration of `K ⊗ N`, for a field extension `K / L`, is defined by
integral weights in each of the first `M > 0` of these bases: its step `i` is spanned by the vectors
`Φ ^ m (e j)` of weight `w m j ≥ i`. This file shows that the filtration is weakly admissible if,
for every `j`, the average of the weights `w m j` over `m < M` is the slope of `e j`
(`LinearMap.isWeaklyAdmissible_of_forall_eq_span`).

This is the situation of a representation of a torus. There the weight spaces are permuted by `Φ`,
and the average of a cocharacter over its Frobenius orbit is compared with the Newton point.

For the proof let `W` be a `Φ`-stable subspace. It has a basis whose coordinate functionals are the
`e`-coordinates at a set `s` of indices. As `Φ W ⊆ W`, the same holds with the same set `s` for all
the bases `Φ ^ m e`. So the Hodge number of `W` is at most `∑_{j ∈ s} w m j` for each `m`. The
average over `m` of these bounds is the sum of the slopes of the `e j` for `j ∈ s`, which is the
Newton number of `W`. No Harder–Narasimhan theory is needed.

Conversely, a weakly admissible filtration bounds the weights along the orbit of an eigenvector of
an iterate of `Φ`; see `TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.DegreeSum`.

## References

* M. Rapoport and Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141, Princeton University Press (1996), Chapter 1.
-/

public section

open Finset Function Module TauCeti
open scoped TensorProduct WithZero

namespace LinearMap

variable {L N ι : Type*} [Field L] [AddCommGroup N] [Module L N] {σ : L →+* L} {Φ : N →ₛₗ[σ] N}

variable {v : Valuation L ℤᵐ⁰} {K : Type*} [Field K] [Algebra L K]

/-- Let the coordinate functionals of a basis `b` of a `Φ`-stable subspace `W` be the coordinates at
`s` in a basis `e`, and let `Φ ^ m` carry `e` and `b` to bases `e'` and `b'`. For the filtration by
the weights `w` of `e'`, the Hodge number of `W` is at most the sum of the `w j` for `j ∈ s`. -/
private theorem hodgeNumber_comap_le_of_iterate {W : Submodule L N} (hW : ∀ x ∈ W, Φ x ∈ W)
    {s : Set ι} [Fintype s] {e e' : Basis ι L N} {b b' : Basis s L W}
    (hb : ∀ (x : W) (j : s), b.repr x j = e.repr x j) {m : ℕ} (he' : ∀ j, e' j = Φ^[m] (e j))
    (hb' : ∀ j, b' j = (Φ.restrict hW)^[m] (b j)) (w : ι → ℤ) :
    hodgeNumber (fun i ↦ (Submodule.span K (e'.baseChange K '' {j | i ≤ w j})).comap
      (W.subtype.baseChange K)) ≤ ∑ j : s, w j := by
  have hσ : (σ : L → L)^[m] = (σ ^ m : L →+* L) := (RingHom.coe_pow σ m).symm
  have hrepr := repr_eq_repr_apply_of_forall_eq (Φ := Φ.semilinearIterate hσ)
    (Ψ := (Φ.restrict hW).semilinearIterate hσ) (f := W.subtype) (f' := W.subtype) (e := e)
    (e' := e') (b := b) (b' := b') (fun x ↦ by
      simpa only [coe_semilinearIterate] using
        ((semiconj_subtype_restrict hW).iterate_right m).eq x)
    (by simpa only [coe_semilinearIterate] using he')
    (by simpa only [coe_semilinearIterate] using hb') hb
  have hcoord (j : s) :
      (b'.baseChange K).coord j = (e'.baseChange K).coord j ∘ₗ W.subtype.baseChange K := by
    ext x
    simp [hrepr]
  exact (e'.baseChange K).hodgeNumber_comap_span_le (b'.baseChange K)
    (fun x j ↦ LinearMap.congr_fun (hcoord j) x) w

/-- **Weak admissibility from weights on an eigenbasis of an iterate.** Let `σ` preserve the
valuation `v`, and let `Φ ^ r (e j) = d j • e j` for a finite basis `e` and nonzero scalars `d j`,
with `r > 0`. Suppose that for each `m < M`, where `M > 0`, the step `i` of the filtration `Fil` is
spanned by the vectors `1 ⊗ Φ ^ m (e j)` with `i ≤ w m j`. If for every `j` the average of the
`w m j` over `m < M` is the additive valuation of `d j` divided by `r`, then `Fil` is weakly
admissible. -/
theorem isWeaklyAdmissible_of_forall_eq_span [FiniteDimensional L N] (hv : ∀ x, v (σ x) = v x)
    {e : Basis ι L N} {r : ℕ} (hr : 0 < r) {d : ι → L} (hd : ∀ j, d j ≠ 0)
    (he : ∀ j, Φ^[r] (e j) = d j • e j) {M : ℕ} (hM : 0 < M) {w : ℕ → ι → ℤ}
    (hw : ∀ j, (∑ m ∈ Finset.range M, w m j : ℚ) / M = (-WithZero.log (v (d j)) : ℤ) / r)
    {Fil : ℤ → Submodule K (K ⊗[L] N)}
    (hFil : ∀ m < M, ∀ i,
      Fil i = Submodule.span K ((fun j ↦ 1 ⊗ₜ[L] Φ^[m] (e j)) '' {j | i ≤ w m j})) :
    Φ.IsWeaklyAdmissible v Fil := by
  classical
  have := Module.Finite.finite_basis e
  have := Fintype.ofFinite ι
  have hM' : (0 : ℚ) < M := by positivity
  have hr' : (0 : ℚ) < r := by positivity
  -- Up to the factors `r` and `M`, the sum of the weights over `m < M` is that of the valuations.
  have hsum {κ : Type _} [Fintype κ] (f : κ → ι) :
      r * ∑ m ∈ Finset.range M, ∑ k, w m (f k) = M * ∑ k, -WithZero.log (v (d (f k))) := by
    rw [sum_comm, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have := hw (f k)
    rw [div_eq_div_iff hM'.ne' hr'.ne'] at this
    exact_mod_cast (mul_comm _ _).trans (this.trans (mul_comm _ _))
  refine ⟨?_, fun W hW ↦ ?_⟩
  · -- For the whole space, the Hodge number is the sum of the weights in each basis `Φ ^ m e`.
    have hH : ∑ _ ∈ Finset.range M, hodgeNumber Fil = ∑ m ∈ Finset.range M, ∑ j, w m j :=
      sum_congr rfl fun m hm ↦ by
        obtain ⟨e', he'⟩ := exists_basis_iterate_apply_eq_of_iterate_eq_smul e hr.ne' hd he m
        have hT : HasFiltrationType Fil (w m) := by
          rw [funext (hFil m (Finset.mem_range.1 hm))]
          simpa only [Basis.baseChange_apply, he'] using
            (e'.baseChange K).hasFiltrationType_span (w m)
        have := Module.Finite.of_basis (e.baseChange K)
        exact hT.hodgeNumber_eq
    rw [sum_const, Finset.card_range, nsmul_eq_mul] at hH
    have h := hsum fun j ↦ j
    rw [← hH, ← mul_newtonNumber_eq_sum hv hd he, mul_left_comm] at h
    exact mul_left_cancel₀ (by positivity) (mul_left_cancel₀ (by positivity) h)
  · obtain ⟨s, b, hb, hbr⟩ := exists_basis_restrict_iterate_eq hW he
    have hle := sum_le_sum fun m (hm : m ∈ Finset.range M) ↦ by
      obtain ⟨e', he'⟩ := exists_basis_iterate_apply_eq_of_iterate_eq_smul e hr.ne' hd he m
      obtain ⟨b', hb'⟩ :=
        exists_basis_iterate_apply_eq_of_iterate_eq_smul b hr.ne' (fun j ↦ hd j) hbr m
      have h := hodgeNumber_comap_le_of_iterate (K := K) hW hb he' hb' (w m)
      simpa only [Basis.baseChange_apply, he', ← hFil m (Finset.mem_range.1 hm)] using h
    rw [sum_const, Finset.card_range, nsmul_eq_mul] at hle
    have h := mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg r)
    rw [hsum fun j : s ↦ j, ← mul_newtonNumber_eq_sum hv (fun j : s ↦ hd j) hbr,
      mul_left_comm] at h
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h (by positivity)) (by positivity)

end LinearMap
