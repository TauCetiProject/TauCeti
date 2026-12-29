/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Perfection
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import TauCeti.RingTheory.Huber.Uniform
import Mathlib.Algebra.CharP.Lemmas
import TauCeti.RingTheory.Perfection
import Mathlib.LinearAlgebra.SModEq.Pow
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# The tilt of a complete uniform Tate ring

Fix a prime `p` and let `B` be a complete Hausdorff uniform Tate ring in which `p` is
topologically nilpotent; `B` is not assumed perfectoid. Its *tilt* is the multiplicative monoid
`B♭ = lim_{x ↦ x ^ p} B` of compatible systems `(x⁽ⁿ⁾)ₙ` with `(x⁽ⁿ⁺¹⁾) ^ p = x⁽ⁿ⁾` (Mathlib's
`Perfection B p`), with coordinatewise multiplication and the *limit addition*
`(x + y)⁽ⁱ⁾ = lim_{m → ∞} (x⁽ⁱ⁺ᵐ⁾ + y⁽ⁱ⁺ᵐ⁾) ^ p ^ m`.
This file constructs that addition and shows that it makes `B♭` a perfect commutative ring of
characteristic `p` (when `B ≠ 0`), functorial in continuous ring homomorphisms `g : B → C`. With
the inverse-limit topology, induced by the coordinates from the product topology on `ℕ → B`, and
the uniform structure of its additive group, `B♭` is a complete Hausdorff topological ring, and
the coordinates and the maps `g♭` are continuous.
Coordinatewise addition is not the ring structure, as it does not in general preserve compatible
systems; when `p = 0` in `B` the two additions agree.

The type synonym `TauCeti.Perfectoid.uniformTilt p B` carries the ring structure, so that it does
not clash with Mathlib's coordinatewise ring structure on `Perfection B p` when `B` has
characteristic `p`.

## Implementation notes

The usual proof of convergence estimates with a power-multiplicative norm. Here the estimates
are made inside the ring, with the power-bounded subring `B°` playing the closed unit ball. For
`c ∈ B°` and `N : ℕ` let `W(c, N) = {z | c * z ^ p ^ N ∈ B°}` (for a power-multiplicative norm,
these are the `z` with `|z| ≤ |c|⁻¹ ^ (1 / p ^ N)`). Since `B°` is integrally closed in `B`, a
product `z₁ ^ a * z₂ ^ b` of elements of `W(c, N)` with `a + b ≤ p ^ N` satisfies
`c * z₁ ^ a * z₂ ^ b ∈ B°`; hence `W(c, N)` is an additive subgroup and degree-`p` monomials in
`W(c, N + 1)` lie in `W(c, N)`. With the binomial theorem this gives, for `β, δ ∈ W(c, N + n)`
and `k ≥ 1`, `(β + p ^ k * δ) ^ p ^ n - β ^ p ^ n ∈ p ^ (k + n) • W(c, N)`.
Every coordinate `x⁽ⁿ⁾` of an element of `B♭` lies in `W(c, n)` once `c` is a power of a
pseudouniformiser with `c * x⁽⁰⁾ ∈ B°`, and `W(c, 0) = c⁻¹ B°` is bounded because `B` is uniform.
So the defining sequence has consecutive differences in `p ^ (m + 1) • c⁻¹ B°`, which tend to zero
because `p` is topologically nilpotent, and its limit is congruent to `x⁽ⁱ⁾ + y⁽ⁱ⁾` modulo
`p • W(c, i)`. The ring axioms follow from this congruence: two sequences congruent modulo `p` in
this sense have the same limit.

The same estimates are uniform: the error `(x + y)⁽ⁱ⁾ - (x⁽ⁱ⁺ᵐ⁾ + y⁽ⁱ⁺ᵐ⁾) ^ p ^ m` lies in
`p ^ (m + 1) c⁻¹ B°` for all `x, y` whose zeroth coordinates are moved into `B°` by `c`, which is an
open condition. So each coordinate of `x + y` is a locally uniform limit of continuous functions,
and addition is continuous. Similarly the coordinates are uniformly continuous on such sets for
the additive uniformity, which contain a member of every Cauchy filter; the limits of the
coordinates of a Cauchy filter then form a compatible system, its limit in `B♭`.

## Main definitions

* `TauCeti.Perfectoid.uniformTilt p B`: the tilt `B♭`, a type synonym for `Perfection B p`.
* `TauCeti.Perfectoid.uniformTilt.commRing`: its commutative ring structure (the instance
  `uniformTilt.instCommRing`), with the multiplication of `Perfection B p` and the limit addition.
* `TauCeti.Perfectoid.uniformTilt.coeff n : uniformTilt p B →* B`: the `n`-th coordinate.
* `TauCeti.Perfectoid.uniformTilt.coeffMonoidWithZeroHom n : uniformTilt p B →*₀ B`: the `n`-th
  coordinate as a monoid-with-zero homomorphism.
* `TauCeti.Perfectoid.uniformTilt.mk`: the element with a given compatible system of coordinates.
* `TauCeti.Perfectoid.uniformTilt.map g hg : uniformTilt p B →+* uniformTilt p C`: the ring
  homomorphism `g♭`, `(x⁽ⁿ⁾)ₙ ↦ (g x⁽ⁿ⁾)ₙ`, induced by a continuous ring homomorphism `g : B → C`.
* `TauCeti.Perfectoid.uniformTilt.instTopologicalSpace`: the inverse-limit topology, and
  `TauCeti.Perfectoid.uniformTilt.instUniformSpace`: the uniform structure of the additive group.

## Main results

* `TauCeti.Perfectoid.uniformTilt.coeff_add`: the limit formula for the coordinates of a sum.
* `TauCeti.Perfectoid.uniformTilt.coeff_add_sub_mem`: for `x, y` with power-bounded zeroth
  coordinates, `(x + y)⁽ⁱ⁾ - x⁽ⁱ⁾ - y⁽ⁱ⁾ ∈ p • B°`.
* `TauCeti.Perfectoid.uniformTilt.coeff_add_sub_mem_of_forall_mem`: for a closed subring
  `A ⊆ B°` and `x, y` with all coordinates in `A`, `(x + y)⁽ⁱ⁾ - x⁽ⁱ⁾ - y⁽ⁱ⁾ ∈ p • A`.
* `TauCeti.Perfectoid.uniformTilt.coeff_add_of_charP`: in characteristic `p` the addition is
  coordinatewise.
* `TauCeti.Perfectoid.uniformTilt.coeff_zero_eq_zero_iff`: in the tilt of a reduced ring, `x♯ = 0`
  only for `x = 0`.
* `TauCeti.Perfectoid.uniformTilt.perfectRing` and `TauCeti.Perfectoid.uniformTilt.charP`: the tilt
  is perfect, and of characteristic `p` when `B` is nonzero.
* `TauCeti.Perfectoid.uniformTilt.coeff_map`, `TauCeti.Perfectoid.uniformTilt.map_id` and
  `TauCeti.Perfectoid.uniformTilt.map_comp`: `g♭` acts coordinatewise, and tilting is a functor.
* `TauCeti.Perfectoid.uniformTilt.coeff_iterateFrobeniusEquiv_symm`: the `m`-th coordinate of the
  `p ^ n`-th root of `x` is `x⁽ᵐ⁺ⁿ⁾`.
* `TauCeti.Perfectoid.uniformTilt.monoidHom_ext`: a multiplicative map from a perfect monoid to a
  tilt is determined by the zeroth coordinates of its values.
* `TauCeti.Perfectoid.uniformTilt.isEmbedding_coeff`: the coordinates embed the tilt into
  `ℕ → B`.
* `TauCeti.Perfectoid.uniformTilt.tendsto_nhds_iff` and
  `TauCeti.Perfectoid.uniformTilt.continuous_iff`: convergence and continuity are coordinatewise.
* `TauCeti.Perfectoid.uniformTilt.instIsTopologicalRing`,
  `TauCeti.Perfectoid.uniformTilt.instCompleteSpace` and
  `TauCeti.Perfectoid.uniformTilt.instT2Space`: the tilt is a complete Hausdorff topological ring.
* `TauCeti.Perfectoid.uniformTilt.continuous_coeff` and
  `TauCeti.Perfectoid.uniformTilt.continuous_map`: the coordinates and `g♭` are continuous.
* `Finset.span_image_uniformTilt_coeff_zero_eq_top_of_exists_isUnit` and
  `Finset.isOpen_span_image_uniformTilt_coeff_zero_of_exists_isUnit`: sharp images of a finite
  subset of `B♭` containing a unit generate the unit (hence open) ideal of `B`.

## References

* K. S. Kedlaya, *Nonarchimedean geometry of Witt vectors and the tilting equivalence*, in
  *Perfectoid Spaces: Lectures from the 2017 Arizona Winter School*, Lemma 2.7.1(a) and (d).
* P. Scholze, *Étale cohomology of diamonds*, Definition 3.9 and Lemma 3.10.
* P. Scholze, *Perfectoid spaces*, Lemma 3.4 and Proposition 5.17.
-/

public section

open Filter Topology Pointwise TauCeti.Huber

namespace TauCeti.Perfectoid

variable (p : ℕ) (B : Type*) [CommRing B]

/-- The *tilt* `B♭ = lim_{x ↦ x ^ p} B` of a complete uniform Tate ring `B` in which `p` is
topologically nilpotent: Mathlib's monoid `Perfection B p` of compatible systems of `p`-th roots,
renamed to carry the ring structure with the limit addition (`uniformTilt.instCommRing`). -/
@[expose] def uniformTilt : Type _ := Perfection B p

variable {p B}

section Bound

variable [hp : Fact p.Prime] [TopologicalSpace B] [NonarchimedeanAddGroup B]
  [SeparatelyContinuousMul B]

variable (p) in
/-- For `c ∈ B°`, the additive subgroup `W(c, N)` of elements `z` with `c * z ^ p ^ N ∈ B°`. -/
private def boundSubgroup (c : powerBoundedSubring B) (N : ℕ) : AddSubgroup B where
  carrier := {z | (c : B) * z ^ p ^ N ∈ powerBoundedSubring B}
  zero_mem' := by
    simp [zero_pow (pow_ne_zero N hp.out.ne_zero), isPowerBounded_zero]
  add_mem' {S T} hS hT := by
    simp only [Set.mem_ofPred_eq] at hS hT ⊢
    rw [add_pow, Finset.mul_sum]
    refine (powerBoundedSubring B).sum_mem fun m hm ↦ ?_
    rw [← mul_assoc]
    exact mul_mem (mul_pow_mul_pow_mem_powerBoundedSubring
      (by have := Finset.mem_range.mp hm; omega) c.property hS hT) (natCast_mem _ _)
  neg_mem' {S} hS := by
    simp only [Set.mem_ofPred_eq] at hS ⊢
    rw [neg_pow, mul_left_comm]
    exact mul_mem (pow_mem (neg_mem (one_mem _)) _) hS

variable (p) in
/-- The additive subgroup `p ^ k • W(c, N)`. -/
private def scaledSubgroup (c : powerBoundedSubring B) (N k : ℕ) : AddSubgroup B :=
  (boundSubgroup p c N).map (AddMonoidHom.mulLeft ((p : B) ^ k))

variable {c : powerBoundedSubring B}

private theorem mem_boundSubgroup {N : ℕ} {z : B} :
    z ∈ boundSubgroup p c N ↔ (c : B) * z ^ p ^ N ∈ powerBoundedSubring B := Iff.rfl

private theorem mem_scaledSubgroup {N k : ℕ} {z : B} :
    z ∈ scaledSubgroup p c N k ↔ ∃ δ ∈ boundSubgroup p c N, (p : B) ^ k * δ = z := by
  simp [scaledSubgroup]

private theorem mem_boundSubgroup_one {N : ℕ} {z : B} :
    z ∈ boundSubgroup p (1 : powerBoundedSubring B) N ↔ z ^ p ^ N ∈ powerBoundedSubring B := by
  rw [mem_boundSubgroup, OneMemClass.coe_one, one_mul]

/-- `W(c, N)` is a module over `B°`. -/
private theorem mul_mem_boundSubgroup {N : ℕ} {a z : B} (ha : a ∈ powerBoundedSubring B)
    (hz : z ∈ boundSubgroup p c N) : a * z ∈ boundSubgroup p c N := by
  rw [mem_boundSubgroup, mul_pow, mul_left_comm]
  exact mul_mem (pow_mem ha _) hz

/-- `z ^ p ^ n` lies in `W(c, M)` exactly when `z` lies in `W(c, M + n)`. -/
private theorem pow_mem_boundSubgroup_iff {M n : ℕ} {z : B} :
    z ^ p ^ n ∈ boundSubgroup p c M ↔ z ∈ boundSubgroup p c (M + n) := by
  rw [mem_boundSubgroup, mem_boundSubgroup, ← pow_mul, ← pow_add, add_comm n]

/-- The subgroups `W(c, N)` decrease with `N`. -/
private theorem boundSubgroup_succ_le (N : ℕ) :
    boundSubgroup p c (N + 1) ≤ boundSubgroup p c N := by
  intro z hz
  rw [mem_boundSubgroup] at hz ⊢
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.two_le; omega⟩
  refine mem_powerBoundedSubring.mpr <| IsPowerBounded.of_pow hp.out.ne_zero <|
    mem_powerBoundedSubring.mp ?_
  have h : ((c : B) * z ^ p ^ N) ^ p = (c : B) ^ q * ((c : B) * z ^ p ^ (N + 1)) := by
    rw [pow_succ, hq]; ring
  rw [h]
  exact mul_mem (pow_mem c.property q) hz

private theorem antitone_boundSubgroup : Antitone (boundSubgroup p c) :=
  antitone_nat_of_succ_le boundSubgroup_succ_le

/-- Monomials of degree `p` in two elements of `W(c, N + 1)` lie in `W(c, N)`. -/
private theorem pow_mul_pow_mem_boundSubgroup {N j l : ℕ} {S T : B} (hjl : j + l = p)
    (hS : S ∈ boundSubgroup p c (N + 1)) (hT : T ∈ boundSubgroup p c (N + 1)) :
    S ^ j * T ^ l ∈ boundSubgroup p c N := by
  rw [mem_boundSubgroup, mul_pow, ← pow_mul, ← pow_mul]
  exact mul_pow_mul_pow_mem_powerBoundedSubring
    (by rw [← add_mul, hjl, pow_succ, mul_comm]) c.property hS hT

/-- A multiple `p ^ e * z` of `z ∈ W(c, N)` lies in `p ^ k • W(c, N)` for `k ≤ e`. -/
private theorem pow_mul_mem_scaledSubgroup {N k e : ℕ} (hke : k ≤ e) {z : B}
    (hz : z ∈ boundSubgroup p c N) : (p : B) ^ e * z ∈ scaledSubgroup p c N k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hke
  refine mem_scaledSubgroup.mpr ⟨(p : B) ^ r * z,
    mul_mem_boundSubgroup (pow_mem (natCast_mem _ p) r) hz, ?_⟩
  ring

/-- **The binomial step for sums**: for `S, T ∈ W(c, N + 1)`,
`(S + T) ^ p - S ^ p - T ^ p ∈ p • W(c, N)`. -/
private theorem add_pow_sub_pow_sub_pow_mem {N : ℕ} {S T : B}
    (hS : S ∈ boundSubgroup p c (N + 1)) (hT : T ∈ boundSubgroup p c (N + 1)) :
    (S + T) ^ p - S ^ p - T ^ p ∈ scaledSubgroup p c N 1 := by
  rw [add_pow_prime_eq' hp.out, add_assoc, add_sub_cancel_left, add_sub_cancel_left,
    Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun j hj ↦ ?_
  have hj := Finset.mem_Ioo.mp hj
  rw [← pow_one (p : B), mul_comm (S ^ j * T ^ (p - j))]
  exact pow_mul_mem_scaledSubgroup le_rfl (mul_mem_boundSubgroup (natCast_mem _ _)
    (pow_mul_pow_mem_boundSubgroup (by omega) hS hT))

/-- **The binomial step for a `p`-adically small perturbation**: for `S, T ∈ W(c, N + 1)` and
`k ≥ 1`, `(S + p ^ k * T) ^ p - S ^ p ∈ p ^ (k + 1) • W(c, N)`. -/
private theorem add_pow_mul_pow_sub_pow_mem {N k : ℕ} (hk : k ≠ 0) {S T : B}
    (hS : S ∈ boundSubgroup p c (N + 1)) (hT : T ∈ boundSubgroup p c (N + 1)) :
    (S + (p : B) ^ k * T) ^ p - S ^ p ∈ scaledSubgroup p c N (k + 1) := by
  have hp2 := hp.out.two_le
  rw [add_pow_prime_eq' hp.out, add_assoc, add_sub_cancel_left, Finset.mul_sum]
  refine add_mem ?_ (AddSubgroup.sum_mem _ fun j hj ↦ ?_)
  · rw [mul_pow, ← pow_mul]
    refine pow_mul_mem_scaledSubgroup
      (le_trans (by omega : k + 1 ≤ k * 2) (Nat.mul_le_mul_left k hp2)) ?_
    have h := (pow_mem_boundSubgroup_iff (c := c) (M := N) (n := 1)).mpr hT
    rwa [pow_one] at h
  · have hj := Finset.mem_Ioo.mp hj
    have h : (p : B) * (S ^ j * ((p : B) ^ k * T) ^ (p - j) * ((p.choose j / p : ℕ) : B)) =
        (p : B) ^ (1 + k * (p - j)) * (((p.choose j / p : ℕ) : B) * (S ^ j * T ^ (p - j))) := by
      rw [mul_pow, ← pow_mul, pow_add]; ring
    rw [h]
    exact pow_mul_mem_scaledSubgroup
      (by have := Nat.le_mul_of_pos_right k (Nat.sub_pos_of_lt hj.2); omega)
      (mul_mem_boundSubgroup (natCast_mem _ _) (pow_mul_pow_mem_boundSubgroup (by omega) hS hT))

/-- The binomial step for negation: for `S ∈ W(c, N + 1)`, `(-S) ^ p + S ^ p ∈ p • W(c, N)`.
It vanishes for odd `p`, and is `2 * S ^ 2` for `p = 2`. -/
private theorem neg_pow_add_pow_mem {N : ℕ} {S : B} (hS : S ∈ boundSubgroup p c (N + 1)) :
    (-S) ^ p + S ^ p ∈ scaledSubgroup p c N 1 := by
  rcases hp.out.eq_two_or_odd' with h | h
  · have hev : Even p := h ▸ even_two
    have h' : (-S) ^ p + S ^ p = (p : B) ^ 1 * S ^ p := by
      rw [hev.neg_pow, pow_one, ← two_mul, h, Nat.cast_ofNat]
    rw [h']
    refine pow_mul_mem_scaledSubgroup le_rfl ?_
    have h'' := (pow_mem_boundSubgroup_iff (c := c) (M := N) (n := 1)).mpr hS
    rwa [pow_one] at h''
  · rw [h.neg_pow, neg_add_cancel]
    exact zero_mem _

/-- **Iterated binomial step**: for `β, δ ∈ W(c, N + n)` and `k ≥ 1`,
`(β + p ^ k * δ) ^ p ^ n - β ^ p ^ n ∈ p ^ (k + n) • W(c, N)`. -/
private theorem add_pow_mul_pow_pow_sub_pow_pow_mem {k : ℕ} (hk : k ≠ 0) :
    ∀ (n N : ℕ) {β δ : B}, β ∈ boundSubgroup p c (N + n) → δ ∈ boundSubgroup p c (N + n) →
      (β + (p : B) ^ k * δ) ^ p ^ n - β ^ p ^ n ∈ scaledSubgroup p c N (k + n)
  | 0, N, β, δ, _, hδ => by
    simpa using mem_scaledSubgroup.mpr ⟨δ, hδ, rfl⟩
  | n + 1, N, β, δ, hβ, hδ => by
    rw [← add_assoc, add_right_comm] at hβ hδ
    obtain ⟨δ', hδ', he⟩ :=
      mem_scaledSubgroup.mp (add_pow_mul_pow_pow_sub_pow_pow_mem hk n (N + 1) hβ hδ)
    have he' : (β + (p : B) ^ k * δ) ^ p ^ n = β ^ p ^ n + (p : B) ^ (k + n) * δ' := by
      rw [he]; ring
    rw [pow_succ, pow_mul, pow_mul, he', ← add_assoc k]
    exact add_pow_mul_pow_sub_pow_mem (by omega) (pow_mem_boundSubgroup_iff.mpr hβ) hδ'

variable (p c) in
/-- A sequence `σ` is *quasi-compatible* for the bound `c` when `σ N ∈ W(c, N)` and
`σ (N + 1) ^ p ≡ σ N` modulo `p • W(c, N)`. Coordinate sequences of elements of the tilt are
compatible, and sums of quasi-compatible sequences are quasi-compatible. -/
private def IsQuasiCompatible (σ : ℕ → B) : Prop :=
  ∀ N, σ N ∈ boundSubgroup p c N ∧ σ (N + 1) ^ p - σ N ∈ scaledSubgroup p c N 1

private theorem IsQuasiCompatible.add {σ τ : ℕ → B} (hσ : IsQuasiCompatible p c σ)
    (hτ : IsQuasiCompatible p c τ) : IsQuasiCompatible p c (σ + τ) := fun N ↦ by
  refine ⟨add_mem (hσ N).1 (hτ N).1, ?_⟩
  have h : (σ + τ) (N + 1) ^ p - (σ + τ) N = ((σ (N + 1) + τ (N + 1)) ^ p - σ (N + 1) ^ p -
      τ (N + 1) ^ p) + (σ (N + 1) ^ p - σ N) + (τ (N + 1) ^ p - τ N) := by
    simp only [Pi.add_apply]; ring
  rw [h]
  exact add_mem (add_mem (add_pow_sub_pow_sub_pow_mem (hσ (N + 1)).1 (hτ (N + 1)).1) (hσ N).2)
    (hτ N).2

private theorem IsQuasiCompatible.neg {σ : ℕ → B} (hσ : IsQuasiCompatible p c σ) :
    IsQuasiCompatible p c (-σ) := fun N ↦ by
  refine ⟨neg_mem (hσ N).1, ?_⟩
  have h : (-σ) (N + 1) ^ p - (-σ) N =
      ((-σ (N + 1)) ^ p + σ (N + 1) ^ p) - (σ (N + 1) ^ p - σ N) := by
    simp only [Pi.neg_apply]; ring
  rw [h]
  exact sub_mem (neg_pow_add_pow_mem (hσ (N + 1)).1) (hσ N).2

/-- A compatible sequence whose zeroth term is moved into `B°` by `c` is quasi-compatible. -/
private theorem isQuasiCompatible_of_pow {σ : ℕ → B} (hσ : ∀ N, σ (N + 1) ^ p = σ N)
    (h0 : (c : B) * σ 0 ∈ powerBoundedSubring B) : IsQuasiCompatible p c σ := by
  have hpow : ∀ N, σ N ^ p ^ N = σ 0 := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [pow_succ', pow_mul, hσ, ih]
  exact fun N ↦ ⟨by rw [mem_boundSubgroup, hpow]; exact h0, by rw [hσ, sub_self]; exact zero_mem _⟩

/-- The coordinate sequence of an element of the tilt is quasi-compatible for any bound moving its
zeroth coordinate into `B°`. -/
private theorem isQuasiCompatible_val (x : Perfection B p)
    (hx : (c : B) * x.val 0 ∈ powerBoundedSubring B) : IsQuasiCompatible p c x.val :=
  isQuasiCompatible_of_pow x.property hx

end Bound

section TiltLim

variable [TopologicalSpace B]

variable (p) in
/-- The limit `lim_{m → ∞} σ (i + m) ^ p ^ m` defining the coordinates of the tilt. -/
private noncomputable def tiltLim (σ : ℕ → B) (i : ℕ) : B :=
  limUnder atTop fun m ↦ σ (i + m) ^ p ^ m

/-- The limit of a compatible sequence is the sequence itself. -/
private theorem tiltLim_of_pow [T2Space B] {σ : ℕ → B} (hσ : ∀ N, σ (N + 1) ^ p = σ N) :
    tiltLim p σ = σ := by
  funext i
  have h : ∀ m, σ (i + m) ^ p ^ m = σ i := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', pow_mul, ← add_assoc, hσ, ih]
  simp only [tiltLim, h]
  exact tendsto_const_nhds.limUnder_eq

end TiltLim

section Huber

variable [hp : Fact p.Prime] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  {c : powerBoundedSubring B}

private theorem isClosed_boundSubgroup (N : ℕ) : IsClosed (boundSubgroup p c N : Set B) :=
  ((powerBoundedSubring B).toAddSubgroup.isClosed_of_isOpen
    (isOpen_powerBoundedSubring B)).preimage (continuous_const.mul (continuous_pow _))

omit hp in
/-- For a unit `c ∈ B°`, the set `c⁻¹ B° = {z | c * z ∈ B°}` is bounded: every neighbourhood `U`
of zero contains `V * c⁻¹ B°` for some neighbourhood `V` of zero, and `V` contains `p ^ (m + 1)`
for large `m` since `p` is topologically nilpotent. -/
private theorem exists_mem_nhds_mul_mem [IsUniform B]
    [hpn : Fact (IsTopologicallyNilpotent (p : B))] (hc : IsUnit (c : B)) {U : Set B}
    (hU : U ∈ 𝓝 0) : ∃ V ∈ 𝓝 (0 : B),
      (∀ v ∈ V, ∀ z, (c : B) * z ∈ powerBoundedSubring B → v * z ∈ U) ∧
        ∀ᶠ m in atTop, (p : B) ^ (m + 1) ∈ V := by
  obtain ⟨V, hV, hVU⟩ := isBounded_iff.mp ((isBounded_singleton ((hc.unit⁻¹ : Bˣ) : B)).mul
    IsUniform.isBounded_powerBoundedSubring) U hU
  exact ⟨V, hV, fun v hv z hz ↦
    hVU (Set.mul_mem_mul hv (Set.mem_mul.mpr ⟨_, rfl, _, hz, hc.unit.inv_mul_cancel_left z⟩)),
    (tendsto_add_atTop_iff_nat 1).mpr hpn.out hV⟩

/-- For a unit `c ∈ B°` and `γ m ∈ W(c, 0)`, the multiples `p ^ m * γ m` tend to zero: `W(c, 0)`
is contained in the bounded set `c⁻¹ B°` and `p` is topologically nilpotent. -/
private theorem tendsto_pow_mul [IsUniform B] [hpn : Fact (IsTopologicallyNilpotent (p : B))]
    (hc : IsUnit (c : B)) {γ : ℕ → B}
    (hγ : ∀ m, γ m ∈ boundSubgroup p c 0) :
    Tendsto (fun m ↦ (p : B) ^ m * γ m) atTop (𝓝 0) := fun U hU ↦ mem_map.mpr <| by
  obtain ⟨V, hV, hVU, -⟩ := exists_mem_nhds_mul_mem (p := p) hc hU
  filter_upwards [hpn.out.eventually_mem hV] with m hm
  have h := hγ m
  rw [mem_boundSubgroup, pow_zero, pow_one] at h
  exact hVU _ hm _ h

end Huber

section Limit

variable [hp : Fact p.Prime] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [IsHuberRing B] [CompleteSpace B] [T2Space B] [IsUniform B]
  [hpn : Fact (IsTopologicallyNilpotent (p : B))] {c : powerBoundedSubring B}

omit [T2Space B] in
/-- **The defining limit exists**: for a quasi-compatible `σ`, the sequence `σ (i + m) ^ p ^ m`
converges, to `σ i + p * G` for some `G ∈ W(c, i)`. -/
private theorem exists_tendsto (hc : IsUnit (c : B)) {σ : ℕ → B}
    (hσ : IsQuasiCompatible p c σ) (i : ℕ) : ∃ G ∈ boundSubgroup p c i,
      Tendsto (fun m ↦ σ (i + m) ^ p ^ m) atTop (𝓝 (σ i + p * G)) := by
  -- consecutive differences lie in `p ^ (m + 1) • W(c, i)`
  have hd : ∀ m, σ (i + (m + 1)) ^ p ^ (m + 1) - σ (i + m) ^ p ^ m ∈
      scaledSubgroup p c i (1 + m) := fun m ↦ by
    obtain ⟨δ, hδ, he⟩ := mem_scaledSubgroup.mp (hσ (i + m)).2
    have h := add_pow_mul_pow_pow_sub_pow_pow_mem one_ne_zero m i (hσ (i + m)).1 hδ
    rw [he, add_sub_cancel, ← pow_mul, ← pow_succ'] at h
    rwa [← add_assoc]
  choose γ hγ hγe using fun m ↦ mem_scaledSubgroup.mp (hd m)
  set f : ℕ → B := fun m ↦ (p : B) ^ m * γ m with hf_def
  have hf : ∀ m, f m ∈ boundSubgroup p c i := fun m ↦
    mul_mem_boundSubgroup (pow_mem (natCast_mem _ p) m) (hγ m)
  have hfs : Summable f := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_pow_mul hc fun m ↦ antitone_boundSubgroup (Nat.zero_le i) (hγ m)
  refine ⟨∑' m, f m, (isClosed_boundSubgroup i).mem_of_tendsto hfs.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun n ↦ AddSubgroup.sum_mem _ fun m _ ↦ hf m), ?_⟩
  -- telescoping: `σ (i + m) ^ p ^ m = σ i + p * ∑_{j < m} f j`
  have htel : ∀ m, σ (i + m) ^ p ^ m = σ i + p * ∑ j ∈ Finset.range m, f j := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := hγe m
      rw [Finset.sum_range_succ]
      simp only [hf_def] at h ⊢
      linear_combination (-1 : B) * h + ih
  simp_rw [htel]
  exact tendsto_const_nhds.add (hfs.hasSum.tendsto_sum_nat.const_mul _)

omit [T2Space B] in
private theorem tendsto_tiltLim (hc : IsUnit (c : B)) {σ : ℕ → B}
    (hσ : IsQuasiCompatible p c σ) (i : ℕ) :
    Tendsto (fun m ↦ σ (i + m) ^ p ^ m) atTop (𝓝 (tiltLim p σ i)) :=
  have ⟨_, _, h⟩ := exists_tendsto hc hσ i
  tendsto_nhds_limUnder ⟨_, h⟩

/-- The limit is congruent to `σ i` modulo `p • W(c, i)`. -/
private theorem tiltLim_sub_mem (hc : IsUnit (c : B)) {σ : ℕ → B}
    (hσ : IsQuasiCompatible p c σ) (i : ℕ) :
    tiltLim p σ i - σ i ∈ scaledSubgroup p c i 1 := by
  obtain ⟨G, hG, h⟩ := exists_tendsto hc hσ i
  rw [tendsto_nhds_unique (tendsto_tiltLim hc hσ i) h, add_sub_cancel_left]
  exact mem_scaledSubgroup.mpr ⟨G, hG, by rw [pow_one]⟩

private theorem tiltLim_succ_pow (hc : IsUnit (c : B)) {σ : ℕ → B}
    (hσ : IsQuasiCompatible p c σ) (i : ℕ) : tiltLim p σ (i + 1) ^ p = tiltLim p σ i := by
  refine tendsto_nhds_unique (((tendsto_tiltLim hc hσ (i + 1)).pow p).congr fun m ↦ ?_)
    ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_tiltLim hc hσ i))
  rw [← pow_mul, ← pow_succ, add_assoc, add_comm 1 m]

/-- The limits form a quasi-compatible (indeed compatible) sequence for the same bound. -/
private theorem isQuasiCompatible_tiltLim (hc : IsUnit (c : B)) {σ : ℕ → B}
    (hσ : IsQuasiCompatible p c σ) : IsQuasiCompatible p c (tiltLim p σ) := fun N ↦ by
  refine ⟨?_, by rw [tiltLim_succ_pow hc hσ, sub_self]; exact zero_mem _⟩
  obtain ⟨G, hG, he⟩ := mem_scaledSubgroup.mp (tiltLim_sub_mem hc hσ N)
  rw [← sub_add_cancel (tiltLim p σ N) (σ N), ← he]
  exact add_mem (mul_mem_boundSubgroup (pow_mem (natCast_mem _ p) 1) hG) (hσ N).1

/-- **Sequences congruent modulo `p` have the same limit.** -/
private theorem tiltLim_congr (hc : IsUnit (c : B)) {σ τ : ℕ → B}
    (hσ : IsQuasiCompatible p c σ) (hτ : IsQuasiCompatible p c τ)
    (h : ∀ N, σ N - τ N ∈ scaledSubgroup p c N 1) : tiltLim p σ = tiltLim p τ := by
  funext i
  have hd : ∀ m, σ (i + m) ^ p ^ m - τ (i + m) ^ p ^ m ∈ scaledSubgroup p c i (1 + m) :=
    fun m ↦ by
      obtain ⟨δ, hδ, he⟩ := mem_scaledSubgroup.mp (h (i + m))
      have := add_pow_mul_pow_pow_sub_pow_pow_mem one_ne_zero m i (hτ (i + m)).1 hδ
      rwa [he, add_sub_cancel] at this
  choose γ hγ hγe using fun m ↦ mem_scaledSubgroup.mp (hd m)
  have h0 : Tendsto (fun m ↦ σ (i + m) ^ p ^ m - τ (i + m) ^ p ^ m) atTop (𝓝 0) := by
    have := (tendsto_pow_mul hc fun m ↦ antitone_boundSubgroup (Nat.zero_le i) (hγ m)).const_mul
      (p : B)
    rw [mul_zero] at this
    refine this.congr fun m ↦ ?_
    rw [← hγe, ← mul_assoc, ← pow_succ', add_comm]
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((tendsto_tiltLim hc hσ i).sub (tendsto_tiltLim hc hτ i)) h0)

end Limit

namespace uniformTilt

/-- The tilt of a subsingleton ring is subsingleton. -/
instance instSubsingleton [Subsingleton B] : Subsingleton (uniformTilt p B) :=
  ⟨fun _ _ ↦ Perfection.extMonoid fun _ ↦ Subsingleton.elim _ _⟩

private theorem val_mul (x y : Perfection B p) : (x * y).val = x.val * y.val := rfl

private theorem val_pow (x : Perfection B p) (i m : ℕ) : x.val (i + m) ^ p ^ m = x.val i :=
  Perfection.coeffMonoidHom_pow_p_pow' x i m

/-- The element of the tilt with a given compatible system `(x n)ₙ` of `p`-th roots as its
coordinates. -/
def mk (x : ℕ → B) (hx : ∀ n, x (n + 1) ^ p = x n) : uniformTilt p B :=
  (⟨x, hx⟩ : Perfection B p)

section Zero

variable [hp : Fact p.Prime]

/-- The zero of the tilt, with all coordinates zero. -/
private def zero' : Perfection B p :=
  ⟨0, fun _ ↦ by simp [hp.out.ne_zero]⟩

private theorem val_zero' : (zero' : Perfection B p).val = 0 := rfl

private theorem zero'_mul (x : Perfection B p) : zero' * x = zero' :=
  Subtype.ext <| funext fun _ ↦ zero_mul _

private theorem mul_zero' (x : Perfection B p) : x * zero' = zero' :=
  Subtype.ext <| funext fun _ ↦ mul_zero _

end Zero

section Topology

variable [TopologicalSpace B]

/-- The *inverse-limit topology* of the tilt: the topology induced by the coordinates
`x ↦ (x⁽ⁿ⁾)ₙ` from the product topology on `ℕ → B`, so that `x` is close to `y` when finitely many
coordinates are. Since each coordinate determines the earlier ones, this is the topology of
`lim_{x ↦ x ^ p} B`. -/
instance instTopologicalSpace : TopologicalSpace (uniformTilt p B) :=
  inferInstanceAs (TopologicalSpace (Perfection B p))

/-- The tilt of a Hausdorff ring is Hausdorff. -/
instance instT2Space [T2Space B] : T2Space (uniformTilt p B) :=
  Perfection.isEmbedding_val.t2Space

end Topology

variable [hp : Fact p.Prime] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [IsTateRing B] [CompleteSpace B] [T2Space B] [IsUniform B]
  [hpn : Fact (IsTopologicallyNilpotent (p : B))]

/-- The limit addition `(x + y)⁽ⁱ⁾ = lim_m (x⁽ⁱ⁺ᵐ⁾ + y⁽ⁱ⁺ᵐ⁾) ^ p ^ m`. -/
private noncomputable def add' (x y : Perfection B p) : Perfection B p :=
  ⟨tiltLim p (x.val + y.val), fun i ↦ by
    obtain ⟨c, hc, h⟩ := IsTateRing.exists_isUnit_mul_mem_powerBoundedSubring
      (Set.toFinite {x.val 0, y.val 0})
    exact tiltLim_succ_pow hc ((isQuasiCompatible_val x (h _ (by simp))).add
      (isQuasiCompatible_val y (h _ (by simp)))) i⟩

/-- The negation `(-x)⁽ⁱ⁾ = lim_m (-x⁽ⁱ⁺ᵐ⁾) ^ p ^ m`: coordinatewise for odd `p`, and the identity
for `p = 2`. -/
private noncomputable def neg' (x : Perfection B p) : Perfection B p :=
  ⟨tiltLim p (-x.val), fun i ↦ by
    obtain ⟨c, hc, h⟩ := IsTateRing.exists_isUnit_mul_mem_powerBoundedSubring
      (Set.toFinite {x.val 0})
    exact tiltLim_succ_pow hc (isQuasiCompatible_val x (h _ (by simp))).neg i⟩

private theorem val_add' (x y : Perfection B p) : (add' x y).val = tiltLim p (x.val + y.val) := rfl

private theorem val_neg' (x : Perfection B p) : (neg' x).val = tiltLim p (-x.val) := rfl

private theorem add'_comm (x y : Perfection B p) : add' x y = add' y x :=
  Subtype.ext <| by rw [val_add', val_add', add_comm]

private theorem add'_zero (x : Perfection B p) : add' x zero' = x :=
  Subtype.ext <| by rw [val_add', val_zero', add_zero, tiltLim_of_pow x.property]

private theorem add'_assoc (x y z : Perfection B p) :
    add' (add' x y) z = add' x (add' y z) := by
  obtain ⟨c, hc, h⟩ := IsTateRing.exists_isUnit_mul_mem_powerBoundedSubring
    (Set.toFinite {x.val 0, y.val 0, z.val 0})
  have hx := isQuasiCompatible_val x (h _ (by simp))
  have hy := isQuasiCompatible_val y (h _ (by simp))
  have hz := isQuasiCompatible_val z (h _ (by simp))
  -- both sides are the limit of `x⁽ⁿ⁾ + y⁽ⁿ⁾ + z⁽ⁿ⁾`
  have key : ∀ {σ τ : ℕ → B}, IsQuasiCompatible p c σ → IsQuasiCompatible p c τ →
      tiltLim p (tiltLim p σ + τ) = tiltLim p (σ + τ) := fun hσ hτ ↦
    tiltLim_congr hc ((isQuasiCompatible_tiltLim hc hσ).add hτ) (hσ.add hτ) fun N ↦ by
      simpa using tiltLim_sub_mem hc hσ N
  refine Subtype.ext ?_
  simp only [val_add']
  rw [key (hx.add hy) hz, add_comm x.val (tiltLim p (y.val + z.val)), key (hy.add hz) hx]
  congr 1
  abel

private theorem neg'_add' (x : Perfection B p) : add' (neg' x) x = zero' := by
  obtain ⟨c, hc, h⟩ := IsTateRing.exists_isUnit_mul_mem_powerBoundedSubring
    (Set.toFinite {x.val 0})
  have hx := isQuasiCompatible_val x (h _ (by simp))
  refine Subtype.ext ?_
  rw [val_add', val_neg',
    tiltLim_congr hc ((isQuasiCompatible_tiltLim hc hx.neg).add hx) (hx.neg.add hx) fun N ↦ by
      simpa using tiltLim_sub_mem hc hx.neg N, neg_add_cancel,
    tiltLim_of_pow fun _ ↦ by simp [hp.out.ne_zero]]
  exact val_zero'.symm

private theorem mul_add' (x y z : Perfection B p) : x * add' y z = add' (x * y) (x * z) := by
  obtain ⟨c, hc, h⟩ := IsTateRing.exists_isUnit_mul_mem_powerBoundedSubring
    (Set.toFinite {y.val 0, z.val 0})
  have hyz := (isQuasiCompatible_val y (h _ (by simp))).add
    (isQuasiCompatible_val z (h _ (by simp)))
  refine Subtype.ext (funext fun i ↦ ?_)
  simp only [val_mul, val_add', Pi.mul_apply]
  -- the defining sequence of the right side is `x⁽ⁱ⁾` times that of `y + z`
  refine (((tendsto_tiltLim hc hyz i).const_mul (x.val i)).congr fun m ↦ ?_).limUnder_eq.symm
  rw [Pi.add_apply, Pi.add_apply, Pi.mul_apply, Pi.mul_apply, ← mul_add, mul_pow, val_pow]

private theorem zero'_add' (x : Perfection B p) : add' zero' x = x := by
  rw [add'_comm]; exact add'_zero x

private theorem add'_mul (x y z : Perfection B p) : add' x y * z = add' (x * z) (y * z) := by
  rw [mul_comm, mul_add', mul_comm z x, mul_comm z y]

/-- The ring structure of the tilt, on the underlying type `Perfection B p`. It is not an instance
there, as it would clash with Mathlib's coordinatewise ring structure in characteristic `p`. -/
@[instance_reducible]
private noncomputable def commRingAux : CommRing (Perfection B p) :=
  { (inferInstance : CommMonoid (Perfection B p)) with
    add := add'
    zero := zero'
    neg := neg'
    add_assoc := add'_assoc
    zero_add := zero'_add'
    add_zero := add'_zero
    add_comm := add'_comm
    neg_add_cancel := neg'_add'
    nsmul := fun n x ↦ @nsmulRec _ ⟨zero'⟩ ⟨add'⟩ n x
    zsmul := fun n x ↦ @zsmulRec _ ⟨zero'⟩ ⟨add'⟩ ⟨neg'⟩ (fun n x ↦ @nsmulRec _ ⟨zero'⟩ ⟨add'⟩ n x)
      n x
    left_distrib := mul_add'
    right_distrib := add'_mul
    zero_mul := zero'_mul
    mul_zero := mul_zero' }

/-- **The tilt is a commutative ring** under the multiplication of `Perfection B p` and the limit
addition `(x + y)⁽ⁱ⁾ = lim_{m → ∞} (x⁽ⁱ⁺ᵐ⁾ + y⁽ⁱ⁺ᵐ⁾) ^ p ^ m` (Kedlaya, *Arizona Winter School
notes*, Lemma 2.7.1(a)); it is registered as the instance `uniformTilt.instCommRing`. Its addition
is characterised by `uniformTilt.coeff_add`. -/
@[instance_reducible]
protected noncomputable def commRing : CommRing (uniformTilt p B) :=
  commRingAux

/-- The tilt carries the ring structure `uniformTilt.commRing`. -/
noncomputable instance instCommRing : CommRing (uniformTilt p B) :=
  uniformTilt.commRing

variable (p B) in
/-- The `n`-th coordinate `x ↦ x⁽ⁿ⁾` of the tilt, a monoid homomorphism to `B`. -/
noncomputable def coeff (n : ℕ) : uniformTilt p B →* B :=
  Perfection.coeffMonoidHom B p n

private theorem coeff_apply (x : uniformTilt p B) (n : ℕ) :
    coeff p B n x = (x : Perfection B p).val n := rfl

/-- The coordinates of `uniformTilt.mk x hx` are the terms of `x`. -/
@[simp]
theorem coeff_mk (x : ℕ → B) (hx : ∀ n, x (n + 1) ^ p = x n) (n : ℕ) :
    coeff p B n (mk x hx) = x n := (rfl)

private theorem coeff_add_eq (x y : uniformTilt p B) (n : ℕ) :
    coeff p B n (x + y) = tiltLim p ((x : Perfection B p).val + (y : Perfection B p).val) n := rfl

/-- Elements of the tilt with the same coordinates are equal. -/
@[ext]
theorem ext {x y : uniformTilt p B} (h : ∀ n, coeff p B n x = coeff p B n y) : x = y :=
  Perfection.extMonoid h

/-- The coordinates form a compatible system of `p`-th roots. -/
@[simp]
theorem coeff_pow_p (x : uniformTilt p B) (n : ℕ) : coeff p B (n + 1) x ^ p = coeff p B n x :=
  Perfection.coeffMonoidHom_pow_p' x n

/-- Every element of the tilt is built by `uniformTilt.mk` from its coordinates. -/
@[simp]
theorem mk_coeff (x : uniformTilt p B) : mk (fun n ↦ coeff p B n x) (coeff_pow_p x) = x := (rfl)

/-- Iterating `coeff_pow_p`: `(x⁽ⁿ⁺ᵐ⁾) ^ p ^ m = x⁽ⁿ⁾`. -/
@[simp]
theorem coeff_pow_p_pow (x : uniformTilt p B) (n m : ℕ) :
    coeff p B (n + m) x ^ p ^ m = coeff p B n x :=
  Perfection.coeffMonoidHom_pow_p_pow' x n m

/-- The coordinates of zero are zero. -/
@[simp]
theorem coeff_zero (n : ℕ) : coeff p B n 0 = 0 := (rfl)

variable (p B) in
/-- The `n`-th coordinate `x ↦ x⁽ⁿ⁾` of the tilt as a monoid-with-zero homomorphism to `B`, so that
lemmas such as `map_div₀` apply to it. -/
noncomputable def coeffMonoidWithZeroHom (n : ℕ) : uniformTilt p B →*₀ B :=
  { coeff p B n with map_zero' := coeff_zero n }

@[simp]
theorem coe_coeffMonoidWithZeroHom (n : ℕ) : ⇑(coeffMonoidWithZeroHom p B n) = coeff p B n :=
  (rfl)

/-- An element of the tilt is a unit exactly when its zeroth coordinate is a unit. -/
@[simp]
theorem isUnit_iff_coeff_zero {x : uniformTilt p B} :
    IsUnit x ↔ IsUnit (coeff p B 0 x) :=
  -- `uniformTilt p B` is `Perfection B p`, with the same multiplication and coordinates
  ⟨fun hx ↦ hx.map _, (Perfection.isLocalHom_coeffMonoidHom (M := B) (p := p) 0).map_nonunit x⟩

/-- **In the tilt of a reduced ring, `x♯ = 0` only for `x = 0`**: every coordinate `x⁽ⁿ⁾` is a
`p ^ n`-th root of `x♯`. -/
@[simp]
theorem coeff_zero_eq_zero_iff [IsReduced B] {x : uniformTilt p B} :
    coeff p B 0 x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ext fun n ↦ ?_, fun h ↦ h ▸ coeff_zero 0⟩
  rw [coeff_zero]
  refine IsReduced.eq_zero _ ⟨p ^ n, ?_⟩
  rw [← h, ← coeff_pow_p_pow x 0 n, zero_add]

/-- **The limit formula for the addition**:
`(x + y)⁽ⁱ⁾ = lim_{m → ∞} (x⁽ⁱ⁺ᵐ⁾ + y⁽ⁱ⁺ᵐ⁾) ^ p ^ m`. -/
theorem coeff_add (x y : uniformTilt p B) (i : ℕ) :
    Tendsto (fun m ↦ (coeff p B (i + m) x + coeff p B (i + m) y) ^ p ^ m) atTop
      (𝓝 (coeff p B i (x + y))) := by
  obtain ⟨c, hc, h⟩ := IsTateRing.exists_isUnit_mul_mem_powerBoundedSubring
    (s := {(x : Perfection B p).val 0, (y : Perfection B p).val 0}) (Set.toFinite _)
  rw [coeff_add_eq]
  simp only [coeff_apply]
  exact tendsto_tiltLim hc ((isQuasiCompatible_val _ (h _ (by simp))).add
    (isQuasiCompatible_val _ (h _ (by simp)))) i

/-- **The coordinates are additive modulo `p`** on elements with power-bounded zeroth coordinate:
`(x + y)⁽ⁱ⁾ - x⁽ⁱ⁾ - y⁽ⁱ⁾ ∈ p • B°`. -/
theorem coeff_add_sub_mem {x y : uniformTilt p B} (hx : coeff p B 0 x ∈ powerBoundedSubring B)
    (hy : coeff p B 0 y ∈ powerBoundedSubring B) (i : ℕ) :
    coeff p B i (x + y) - coeff p B i x - coeff p B i y ∈
      (p : B) • (powerBoundedSubring B : Set B) := by
  rw [coeff_apply] at hx hy
  -- the bound `c = 1` works, and `W(1, i) ⊆ W(1, 0) = B°`
  have h1 := (isQuasiCompatible_val (c := 1) (x : Perfection B p)
    (by rwa [OneMemClass.coe_one, one_mul])).add
    (isQuasiCompatible_val (c := 1) (y : Perfection B p) (by rwa [OneMemClass.coe_one, one_mul]))
  obtain ⟨δ, hδ, he⟩ := mem_scaledSubgroup.mp (tiltLim_sub_mem isUnit_one h1 i)
  have hδ0 := antitone_boundSubgroup (Nat.zero_le i) hδ
  rw [mem_boundSubgroup_one, pow_zero, pow_one] at hδ0
  refine ⟨δ, hδ0, ?_⟩
  simp only [Pi.add_apply, pow_one] at he
  simp only [smul_eq_mul]
  rw [coeff_add_eq]
  simp only [coeff_apply]
  linear_combination he

/-- **The coordinates are additive modulo `p` on a closed subring of `B°`**: if all coordinates of
`x` and `y` lie in a closed subring `A ⊆ B°`, then `(x + y)⁽ⁱ⁾ - x⁽ⁱ⁾ - y⁽ⁱ⁾ ∈ p • A`. -/
theorem coeff_add_sub_mem_of_forall_mem {A : Subring B} (hA : IsClosed (A : Set B))
    (hAB : A ≤ powerBoundedSubring B) {x y : uniformTilt p B} (hx : ∀ n, coeff p B n x ∈ A)
    (hy : ∀ n, coeff p B n y ∈ A) (i : ℕ) :
    coeff p B i (x + y) - coeff p B i x - coeff p B i y ∈ (p : B) • (A : Set B) := by
  set s : ℕ → B := fun m ↦ (coeff p B (i + m) x + coeff p B (i + m) y) ^ p ^ m with hs
  -- consecutive terms of the defining sequence differ by `p ^ (m + 1) * d m` with `d m ∈ A`:
  -- in `A`, `(a + b) ^ p ≡ a ^ p + b ^ p` modulo `p`, hence `(a + b) ^ p ^ (m + 1)` and
  -- `(a ^ p + b ^ p) ^ p ^ m` are congruent modulo `p ^ (m + 1)`
  have hd : ∀ m, ∃ d : A, s (m + 1) - s m = (p : B) ^ (m + 1) * d := fun m ↦ by
    set a : A := ⟨_, hx (i + m + 1)⟩
    set b : A := ⟨_, hy (i + m + 1)⟩
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out a b
    have hmod : (a + b) ^ p ≡ a ^ p + b ^ p [SMOD Ideal.span {(p : A)}] := by
      rw [SModEq.sub_mem, hr, Ideal.mem_span_singleton]
      exact ⟨a * b * r, by ring⟩
    have h := SModEq.pow_pow_add_one (Ideal.subset_span rfl) hmod m
    rw [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← pow_mul,
      ← pow_succ'] at h
    obtain ⟨d, hd⟩ := h
    refine ⟨d, ?_⟩
    simpa [hs, a, b, ← add_assoc] using congrArg Subtype.val hd
  choose d hd using hd
  set f : ℕ → B := fun m ↦ (p : B) ^ m * d m with hf_def
  have hf : ∀ m, f m ∈ A := fun m ↦ mul_mem (pow_mem (natCast_mem _ p) m) (d m).property
  have hfs : Summable f := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
    rw [Nat.cofinite_eq_atTop]
    exact IsUniform.isBounded_powerBoundedSubring.tendsto_mul hpn.out
      (Eventually.of_forall fun m ↦ hAB (d m).property)
  -- telescoping: `s m = s 0 + p * ∑_{j < m} f j`
  have htel : ∀ m, s m = s 0 + p * ∑ j ∈ Finset.range m, f j := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      simp only [hf_def]
      linear_combination hd m + ih
  have hlim : coeff p B i (x + y) = s 0 + p * ∑' m, f m :=
    tendsto_nhds_unique (coeff_add x y i) <| (tendsto_const_nhds.add
      (hfs.hasSum.tendsto_sum_nat.const_mul _)).congr fun m ↦ (htel m).symm
  refine Set.mem_smul_set.mpr ⟨∑' m, f m, hA.mem_of_tendsto hfs.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun n ↦ A.sum_mem fun m _ ↦ hf m), ?_⟩
  rw [smul_eq_mul, hlim]
  simp only [hs, add_zero, pow_zero, pow_one]
  ring

/-- **In characteristic `p` the addition is coordinatewise.** -/
@[simp]
theorem coeff_add_of_charP [CharP B p] (x y : uniformTilt p B) (n : ℕ) :
    coeff p B n (x + y) = coeff p B n x + coeff p B n y := by
  refine tendsto_nhds_unique (coeff_add x y n) (tendsto_const_nhds.congr fun m ↦ ?_)
  rw [add_pow_char_pow, coeff_pow_p_pow, coeff_pow_p_pow]

/-- **The tilt is perfect**: `x ↦ x ^ p` is bijective, with inverse shifting the coordinates. -/
instance perfectRing : PerfectRing (uniformTilt p B) p :=
  inferInstanceAs (PerfectRing (Perfection B p) p)

/-- The tilt of a nonzero ring is nonzero. -/
instance nontrivial [Nontrivial B] : Nontrivial (uniformTilt p B) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg (coeff p B 0) h)⟩⟩

/-- The coordinates of the natural number `n` in the tilt are congruent to `n` modulo `p • B°`. -/
private theorem coeff_natCast_sub_mem (n N : ℕ) :
    coeff p B N (n : uniformTilt p B) - n ∈ scaledSubgroup p (1 : powerBoundedSubring B) N 1 := by
  induction n generalizing N with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero, coeff_zero, sub_zero]
    exact zero_mem _
  | succ n ih =>
    -- the zeroth coordinate of `n` is power-bounded, so `1` bounds both summands of `n + 1`
    have hn0 : coeff p B 0 (n : uniformTilt p B) ∈ powerBoundedSubring B := by
      obtain ⟨δ, hδ, he⟩ := mem_scaledSubgroup.mp (ih 0)
      rw [mem_boundSubgroup_one, pow_zero, pow_one] at hδ
      rw [← sub_add_cancel (coeff p B 0 (n : uniformTilt p B)) n, ← he]
      exact add_mem (mul_mem (pow_mem (natCast_mem _ _) _) hδ) (natCast_mem _ _)
    set σ : ℕ → B := fun k ↦ coeff p B k (n : uniformTilt p B) + 1 with hσ_def
    have hσ : IsQuasiCompatible p (1 : powerBoundedSubring B) σ :=
      (isQuasiCompatible_val (c := 1) _ (by rw [OneMemClass.coe_one, one_mul]; exact hn0)).add
        (isQuasiCompatible_val (c := 1) (1 : uniformTilt p B)
          (by rw [OneMemClass.coe_one, one_mul]; exact one_mem _))
    -- `σ` is the coordinatewise sum of the coordinate sequences of `n` and `1`
    have hadd : coeff p B N ((n : uniformTilt p B) + 1) = tiltLim p σ N := coeff_add_eq _ _ N
    have h := add_mem (tiltLim_sub_mem isUnit_one hσ N) (ih N)
    rw [Nat.cast_succ, Nat.cast_succ, hadd]
    convert h using 1
    rw [hσ_def]
    ring

/-- **The tilt of a nonzero ring has characteristic `p`.** -/
instance charP [Nontrivial B] : CharP (uniformTilt p B) p := by
  refine (CharP.charP_iff_prime_eq_zero hp.out).mpr (ext fun N ↦ ?_)
  rw [coeff_zero]
  -- the coordinates of `p` are the limits `lim_m p ^ p ^ m = 0` of the constant sequence `p`
  have hp0 : coeff p B 0 (p : uniformTilt p B) ∈ powerBoundedSubring B := by
    obtain ⟨δ, hδ, he⟩ := mem_scaledSubgroup.mp (coeff_natCast_sub_mem (p := p) (B := B) p 0)
    rw [mem_boundSubgroup_one, pow_zero, pow_one] at hδ
    rw [← sub_add_cancel (coeff p B 0 (p : uniformTilt p B)) p, ← he]
    exact add_mem (mul_mem (pow_mem (natCast_mem _ _) _) hδ) (natCast_mem _ _)
  have hσ := isQuasiCompatible_val (c := 1) (p : uniformTilt p B)
    (by rw [OneMemClass.coe_one, one_mul]; exact hp0)
  have hconst : IsQuasiCompatible p (1 : powerBoundedSubring B) fun _ ↦ (p : B) := fun M ↦ by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.two_le; omega⟩
    refine ⟨mem_boundSubgroup_one.mpr (pow_mem (natCast_mem _ p) _),
      mem_scaledSubgroup.mpr ⟨(p : B) ^ q - 1, mem_boundSubgroup_one.mpr
        (pow_mem (sub_mem (pow_mem (natCast_mem _ p) q) (one_mem _)) _), ?_⟩⟩
    rw [pow_one, mul_sub, mul_one, ← pow_succ', ← hq]
  have h := congrFun (tiltLim_congr isUnit_one hσ hconst
    fun M ↦ coeff_natCast_sub_mem (p := p) (B := B) p M) N
  rw [tiltLim_of_pow (p : uniformTilt p B).property] at h
  rw [coeff_apply, h]
  exact tendsto_nhds_unique (tendsto_tiltLim isUnit_one hconst N)
    (hpn.out.comp (tendsto_atTop_mono (fun m ↦ (Nat.lt_pow_self hp.out.one_lt).le) tendsto_id))

/-- The `m`-th coordinate of the `p ^ n`-th root of `x` is the `(m + n)`-th coordinate of `x`. -/
@[simp]
theorem coeff_iterateFrobeniusEquiv_symm [Nontrivial B] (m n : ℕ) (x : uniformTilt p B) :
    coeff p B m ((iterateFrobeniusEquiv (uniformTilt p B) p n).symm x) = coeff p B (m + n) x := by
  obtain ⟨y, rfl⟩ := (iterateFrobeniusEquiv (uniformTilt p B) p n).surjective x
  rw [RingEquiv.symm_apply_apply, iterateFrobeniusEquiv_def, map_pow, coeff_pow_p_pow]

section Topology

/-- The coordinates `x ↦ (x⁽ⁿ⁾)ₙ` embed the tilt, with its inverse-limit topology, into the
product `ℕ → B`. -/
theorem isEmbedding_coeff : IsEmbedding fun (x : uniformTilt p B) n ↦ coeff p B n x :=
  Perfection.isEmbedding_val

/-- A sequence converges in the tilt exactly when each of its coordinates converges. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {f : ι → uniformTilt p B}
    {x : uniformTilt p B} :
    Tendsto f l (𝓝 x) ↔ ∀ n, Tendsto (fun i ↦ coeff p B n (f i)) l (𝓝 (coeff p B n x)) :=
  isEmbedding_coeff.isInducing.tendsto_nhds_iff.trans tendsto_pi_nhds

/-- A map into the tilt is continuous exactly when each of its coordinates is. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → uniformTilt p B} :
    Continuous f ↔ ∀ n, Continuous fun a ↦ coeff p B n (f a) :=
  isEmbedding_coeff.isInducing.continuous_iff.trans continuous_pi_iff

/-- Each coordinate `x ↦ x⁽ⁿ⁾` of the tilt is continuous; for `n = 0` this is continuity of the
sharp map `x ↦ x♯`. -/
@[fun_prop, continuity]
theorem continuous_coeff (n : ℕ) : Continuous (coeff p B n) :=
  continuous_iff.mp continuous_id n

/-- The defining sequence `(x⁽ⁱ⁺ᵐ⁾ + y⁽ⁱ⁺ᵐ⁾) ^ p ^ m` of `(x + y)⁽ⁱ⁾` approximates it modulo
`p ^ (m + 1) c⁻¹ B°`, uniformly over the `x, y` whose zeroth coordinates are moved into `B°` by
the unit `c ∈ B°`. -/
private theorem coeff_add_sub_pow_mem {c : powerBoundedSubring B} (hc : IsUnit (c : B))
    {x y : uniformTilt p B} (hx : (c : B) * coeff p B 0 x ∈ powerBoundedSubring B)
    (hy : (c : B) * coeff p B 0 y ∈ powerBoundedSubring B) (i m : ℕ) :
    ∃ δ, (c : B) * δ ∈ powerBoundedSubring B ∧
      (coeff p B (i + m) x + coeff p B (i + m) y) ^ p ^ m - coeff p B i (x + y) =
        (p : B) ^ (m + 1) * δ := by
  rw [coeff_apply] at hx hy
  have hσ := (isQuasiCompatible_val _ hx).add (isQuasiCompatible_val _ hy)
  -- `(x + y)⁽ⁱ⁺ᵐ⁾ = x⁽ⁱ⁺ᵐ⁾ + y⁽ⁱ⁺ᵐ⁾ + p δ`, and raising to the power `p ^ m` multiplies the error
  -- by `p ^ m`
  obtain ⟨δ, hδ, he⟩ := mem_scaledSubgroup.mp (tiltLim_sub_mem hc hσ (i + m))
  obtain ⟨γ, hγ, he'⟩ := mem_scaledSubgroup.mp
    (add_pow_mul_pow_pow_sub_pow_pow_mem one_ne_zero m i (hσ (i + m)).1 hδ)
  have hγ0 := antitone_boundSubgroup (Nat.zero_le i) hγ
  rw [mem_boundSubgroup, pow_zero, pow_one] at hγ0
  refine ⟨-γ, by rw [mul_neg]; exact neg_mem hγ0, ?_⟩
  have ht : coeff p B (i + m) (x + y) = (x.val + y.val) (i + m) + (p : B) ^ 1 * δ := by
    rw [coeff_add_eq]
    linear_combination -he
  rw [← coeff_pow_p_pow (x + y) i m, ht]
  simp only [Pi.add_apply, coeff_apply] at he' ⊢
  linear_combination he'

/-- **Addition on the tilt is continuous**: each coordinate `(x + y)⁽ⁱ⁾` is the locally uniform
limit of the continuous functions `(x⁽ⁱ⁺ᵐ⁾ + y⁽ⁱ⁺ᵐ⁾) ^ p ^ m`. Multiplication is coordinatewise,
so `uniformTilt.instIsTopologicalRing` needs only this. -/
private theorem continuous_add' :
    Continuous fun q : uniformTilt p B × uniformTilt p B ↦ q.1 + q.2 := by
  refine continuous_iff.mpr fun i ↦ TendstoLocallyUniformly.continuous (p := atTop)
    (F := fun m q ↦ (coeff p B (i + m) q.1 + coeff p B (i + m) q.2) ^ p ^ m) ?_
    (Frequently.of_forall fun m ↦ by fun_prop)
  refine (IsTopologicalAddGroup.tendstoLocallyUniformly_iff _ _ _
    IsUniformAddGroup.rightUniformSpace_eq).mpr fun U hU q₀ ↦ ?_
  -- a unit `c ∈ B°` bounds the zeroth coordinates near `q₀`, and the errors then lie in
  -- `p ^ (m + 1) c⁻¹ B°`, which is eventually inside `U`
  obtain ⟨c, hc, h⟩ := IsTateRing.exists_isUnit_mul_mem_powerBoundedSubring
    (s := {coeff p B 0 q₀.1, coeff p B 0 q₀.2}) (Set.toFinite _)
  have hopen (f : uniformTilt p B × uniformTilt p B → uniformTilt p B) (hf : Continuous f) :
      IsOpen {q | (c : B) * coeff p B 0 (f q) ∈ powerBoundedSubring B} :=
    (isOpen_powerBoundedSubring B).preimage (by fun_prop)
  obtain ⟨V, -, hVU, hpV⟩ := exists_mem_nhds_mul_mem (p := p) hc hU
  refine ⟨_, ((hopen _ continuous_fst).inter (hopen _ continuous_snd)).mem_nhds
    ⟨h _ (by simp), h _ (by simp)⟩, ?_⟩
  filter_upwards [hpV] with m hm q hq
  obtain ⟨δ, hδ, he⟩ := coeff_add_sub_pow_mem hc hq.1 hq.2 i m
  rw [he]
  exact hVU _ hm _ hδ

/-- **The tilt is a topological ring** for the inverse-limit topology (Kedlaya, *Arizona Winter
School notes*, Lemma 2.7.1(a)). -/
instance instIsTopologicalRing : IsTopologicalRing (uniformTilt p B) :=
  have hmul : Continuous fun q : uniformTilt p B × uniformTilt p B ↦ q.1 * q.2 :=
    continuous_iff.mpr fun n ↦ by simp only [map_mul]; fun_prop
  { continuous_add := continuous_add'
    continuous_mul := hmul
    continuous_neg :=
      (hmul.comp ((continuous_const (y := (-1 : uniformTilt p B))).prodMk continuous_id)).congr
        neg_one_mul }

/-- Adding an element of the neighbourhood `{d | d⁽⁰⁾ ∈ B°}` of zero preserves the bound `c` on
the zeroth coordinate. -/
private theorem mul_coeff_zero_add_mem {c : powerBoundedSubring B} (hc : IsUnit (c : B))
    {x d : uniformTilt p B} (hx : (c : B) * coeff p B 0 x ∈ powerBoundedSubring B)
    (hd : coeff p B 0 d ∈ powerBoundedSubring B) :
    (c : B) * coeff p B 0 (x + d) ∈ powerBoundedSubring B := by
  have hd' : (c : B) * coeff p B 0 d ∈ powerBoundedSubring B := mul_mem c.property hd
  obtain ⟨δ, hδ, he⟩ := coeff_add_sub_pow_mem hc hx hd' 0 0
  simp only [add_zero, pow_zero, pow_one, zero_add] at he
  have h : (c : B) * coeff p B 0 (x + d) =
      (c : B) * coeff p B 0 x + (c : B) * coeff p B 0 d - p * ((c : B) * δ) := by
    linear_combination (-(c : B)) * he
  rw [h]
  exact sub_mem (add_mem hx hd') (mul_mem (natCast_mem _ p) hδ)

/-- Each coordinate of the tilt is uniformly continuous on the set `{x | c * x⁽⁰⁾ ∈ B°}`, for the
uniform structure of the additive group of the tilt. -/
private theorem exists_coeff_add_sub_mem {c : powerBoundedSubring B} (hc : IsUnit (c : B))
    (n : ℕ) {U : Set B} (hU : U ∈ 𝓝 0) : ∃ W ∈ 𝓝 (0 : uniformTilt p B), ∀ x d,
      (c : B) * coeff p B 0 x ∈ powerBoundedSubring B → d ∈ W →
        coeff p B n (x + d) - coeff p B n x ∈ U := by
  obtain ⟨U₁, hU₁⟩ := NonarchimedeanAddGroup.is_nonarchimedean U hU
  obtain ⟨V, hV, hS, hpV⟩ := exists_mem_nhds_mul_mem (p := p) hc (U₁.isOpen.mem_nhds U₁.zero_mem)
  obtain ⟨m, hm⟩ := hpV.exists
  have hB : (powerBoundedSubring B : Set B) ∈ 𝓝 0 :=
    (isOpen_powerBoundedSubring B).mem_nhds (zero_mem _)
  have hnhds (k : ℕ) {T : Set B} (hT : T ∈ 𝓝 0) : {d | coeff p B k d ∈ T} ∈ 𝓝 0 :=
    (continuous_coeff k).continuousAt.preimage_mem_nhds (by rwa [coeff_zero])
  refine ⟨_, inter_mem (hnhds 0 hB) (hnhds (n + m) (inter_mem hV hB)), fun x d hx hd ↦ hU₁ ?_⟩
  obtain ⟨hd0, hdV, hdB⟩ := hd
  -- with `α = x⁽ⁿ⁺ᵐ⁾` and `δ = d⁽ⁿ⁺ᵐ⁾`, the difference is `(α + δ) ^ p ^ m - α ^ p ^ m` up to an
  -- error in `p ^ (m + 1) c⁻¹ B°`, and every binomial term contains a factor `δ ∈ V`
  obtain ⟨ε, hε, he⟩ := coeff_add_sub_pow_mem hc hx (mul_mem c.property hd0) n m
  set α := coeff p B (n + m) x
  set δ := coeff p B (n + m) d
  have hbin : (α + δ) ^ p ^ m - α ^ p ^ m =
      ∑ j ∈ Finset.range (p ^ m), α ^ j * δ ^ (p ^ m - j) * (p ^ m).choose j := by
    rw [add_pow, Finset.sum_range_succ]
    simp
  have h : coeff p B n (x + d) - coeff p B n x =
      (∑ j ∈ Finset.range (p ^ m), α ^ j * δ ^ (p ^ m - j) * (p ^ m).choose j) -
        (p : B) ^ (m + 1) * ε := by
    rw [← hbin, ← coeff_pow_p_pow x n m]
    linear_combination (-1 : B) * he
  rw [h]
  refine sub_mem (sum_mem fun j hj ↦ ?_) (hS _ hm ε hε)
  have hj := Finset.mem_range.mp hj
  obtain ⟨k, hk⟩ : ∃ k, p ^ m - j = k + 1 := ⟨p ^ m - j - 1, by omega⟩
  have hα : (c : B) * α ^ j ∈ powerBoundedSubring B := by
    have hx' : (c : B) * α ^ p ^ (n + m) ∈ powerBoundedSubring B := by
      have h0 := coeff_pow_p_pow x 0 (n + m)
      rw [zero_add] at h0
      rwa [← h0] at hx
    simpa using mul_pow_mul_pow_mem_powerBoundedSubring (b := 0)
      ((hj.le.trans (Nat.pow_le_pow_right hp.out.pos (Nat.le_add_left m n))).trans (by simp))
      c.property hx' hx'
  rw [hk, pow_succ', show α ^ j * (δ * δ ^ k) * ((p ^ m).choose j : B) =
    δ * (α ^ j * δ ^ k * (p ^ m).choose j) by ring]
  refine hS _ hdV _ ?_
  rw [show (c : B) * (α ^ j * δ ^ k * (p ^ m).choose j) =
    (c : B) * α ^ j * δ ^ k * (p ^ m).choose j by ring]
  exact mul_mem (mul_mem hα (pow_mem hdB k)) (natCast_mem _ _)

/-- The uniform structure of the tilt: that of its additive topological group. -/
noncomputable instance instUniformSpace : UniformSpace (uniformTilt p B) :=
  IsTopologicalAddGroup.rightUniformSpace (uniformTilt p B)

/-- The tilt is a uniform additive group for `uniformTilt.instUniformSpace`. -/
instance instIsUniformAddGroup : IsUniformAddGroup (uniformTilt p B) :=
  isUniformAddGroup_of_addCommGroup

/-- **The tilt is complete** for the uniform structure of its additive group (Kedlaya, *Arizona
Winter School notes*, Lemma 2.7.1(a)). -/
instance instCompleteSpace : CompleteSpace (uniformTilt p B) := by
  refine ⟨fun {F} hF ↦ ?_⟩
  have hFne := hF.1
  have hcauchy (n : ℕ) : Cauchy (map (coeff p B n) F) := by
    refine (IsUniformAddGroup.cauchy_map_iff_tendsto F _).mpr ⟨hFne, fun U hU ↦ ?_⟩
    have hF' := ((IsUniformAddGroup.cauchy_iff_tendsto F).mp hF).2
    -- a set `A ∈ F` of differences in `{d | d⁽⁰⁾ ∈ B°}` has a common bound `c` on zeroth
    -- coordinates
    obtain ⟨A, hA, hAA⟩ := mem_prod_self_iff.mp (hF' ((continuous_coeff 0).continuousAt
      |>.preimage_mem_nhds (by rw [coeff_zero]; exact
        (isOpen_powerBoundedSubring B).mem_nhds (zero_mem _))))
    obtain ⟨a₀, ha₀⟩ := hFne.nonempty_of_mem hA
    obtain ⟨c, hc, hc₀⟩ := IsTateRing.exists_isUnit_mul_mem_powerBoundedSubring
      (s := {coeff p B 0 a₀}) (Set.toFinite _)
    have hbound : ∀ a ∈ A, (c : B) * coeff p B 0 a ∈ powerBoundedSubring B := fun a ha ↦ by
      simpa using mul_coeff_zero_add_mem hc (hc₀ _ rfl) (hAA (Set.mk_mem_prod ha ha₀))
    obtain ⟨W, hW, hWU⟩ := exists_coeff_add_sub_mem (p := p) hc n hU
    refine mem_map.mpr ?_
    filter_upwards [mem_map.mp (hF' hW), prod_mem_prod hA hA] with q hq hqA
    simpa using hWU q.2 (q.1 - q.2) (hbound _ hqA.2) hq
  choose L hL using fun n ↦ CompleteSpace.complete (hcauchy n)
  replace hL : ∀ n, Tendsto (coeff p B n) F (𝓝 (L n)) := hL
  have hpow (n : ℕ) : L (n + 1) ^ p = L n :=
    tendsto_nhds_unique (((hL (n + 1)).pow p).congr fun x ↦ coeff_pow_p x n) (hL n)
  exact ⟨mk L hpow, (tendsto_nhds_iff (f := id)).mpr fun n ↦ by simpa using hL n⟩

/-- Topological nilpotence in the tilt is detected by the zeroth coordinate. -/
@[simp]
theorem isTopologicallyNilpotent_iff_coeff_zero {x : uniformTilt p B} :
    IsTopologicallyNilpotent x ↔ IsTopologicallyNilpotent (coeff p B 0 x) := by
  constructor
  · intro hx
    simpa only [IsTopologicallyNilpotent, Function.comp_def, map_pow, coeff_zero] using
      (continuous_coeff 0).continuousAt.tendsto.comp hx
  · intro hx
    apply tendsto_nhds_iff.mpr
    intro n
    simp only [map_pow, coeff_zero]
    apply (isTopologicallyNilpotent_pow_iff (pow_ne_zero n hp.out.ne_zero)).mp
    simpa only [← coeff_pow_p_pow x 0 n, zero_add] using hx

end Topology

section Map

variable {C D : Type*} [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
  [IsTateRing C] [CompleteSpace C] [T2Space C] [IsUniform C]
  [Fact (IsTopologicallyNilpotent (p : C))]
  [CommRing D] [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
  [IsTateRing D] [CompleteSpace D] [T2Space D] [IsUniform D]
  [Fact (IsTopologicallyNilpotent (p : D))]

/-- **Functoriality of the tilt**: a continuous ring homomorphism `g : B → C` induces the ring
homomorphism `g♭ : B♭ → C♭`, `(x⁽ⁿ⁾)ₙ ↦ (g x⁽ⁿ⁾)ₙ` (Kedlaya, *Arizona Winter School notes*,
Lemma 2.7.1(d)). Continuity of `g` is what makes `g♭` additive for the limit addition. -/
noncomputable def map (g : B →+* C) (hg : Continuous g) : uniformTilt p B →+* uniformTilt p C :=
  { (Perfection.mapMonoidHom p g.toMonoidHom : uniformTilt p B →* uniformTilt p C) with
    map_zero' := ext fun n ↦
      (Perfection.coeffMonoidHom_mapMonoidHom p g.toMonoidHom (0 : uniformTilt p B) n).trans
        (map_zero g)
    map_add' := fun x y ↦ ext fun n ↦ by
      -- both sides are the limit of `(g x⁽ⁿ⁺ᵐ⁾ + g y⁽ⁿ⁺ᵐ⁾) ^ p ^ m`
      refine tendsto_nhds_unique ((hg.tendsto _).comp (coeff_add x y n))
        ((coeff_add _ _ n).congr fun m ↦ ?_)
      simp only [Function.comp_apply, map_pow, map_add]
      rfl }

/-- The coordinates of `g♭ x` are the images under `g` of the coordinates of `x`; for `n = 0` this
is `(g♭ x)♯ = g x♯`. -/
@[simp]
theorem coeff_map (g : B →+* C) (hg : Continuous g) (x : uniformTilt p B) (n : ℕ) :
    coeff p C n (map g hg x) = g (coeff p B n x) :=
  Perfection.coeffMonoidHom_mapMonoidHom p g.toMonoidHom x n

/-- The identity of `B` induces the identity of the tilt. -/
@[simp]
theorem map_id : map (RingHom.id B) continuous_id = RingHom.id (uniformTilt p B) :=
  RingHom.ext fun _ ↦ ext fun _ ↦ by simp

/-- Tilting is functorial: `(g₂ ∘ g₁)♭ = g₂♭ ∘ g₁♭`. -/
theorem map_comp (g₁ : B →+* C) (hg₁ : Continuous g₁) (g₂ : C →+* D) (hg₂ : Continuous g₂) :
    map (g₂.comp g₁) (hg₂.comp hg₁) = (map g₂ hg₂).comp (map (p := p) g₁ hg₁) :=
  RingHom.ext fun _ ↦ ext fun _ ↦ by simp

/-- Pointwise form of `uniformTilt.map_comp`. -/
@[simp]
theorem map_map (g₁ : B →+* C) (hg₁ : Continuous g₁) (g₂ : C →+* D) (hg₂ : Continuous g₂)
    (x : uniformTilt p B) : map g₂ hg₂ (map g₁ hg₁ x) = map (g₂.comp g₁) (hg₂.comp hg₁) x :=
  ext fun _ ↦ by simp

/-- The ring homomorphism `g♭` induced by a continuous `g` is continuous. -/
@[fun_prop, continuity]
theorem continuous_map (g : B →+* C) (hg : Continuous g) : Continuous (map (p := p) g hg) :=
  continuous_iff.mpr fun n ↦ by simp only [coeff_map]; fun_prop

/-- **A multiplicative map from a perfect monoid to a tilt is determined by the zeroth coordinates
of its values.** -/
theorem monoidHom_ext {M : Type*} [CommMonoid M] [PerfectRing M p] {f g : M →* uniformTilt p C}
    (h : ∀ x, coeff p C 0 (f x) = coeff p C 0 (g x)) : f = g :=
  -- `uniformTilt p C` is the type synonym `Perfection C p` with the same multiplication, and the
  -- inverse of Mathlib's `Perfection.liftMonoidHom` is composition with the zeroth coordinate
  (Perfection.liftMonoidHom p M C).symm.injective (MonoidHom.ext h)

end Map

end uniformTilt

end TauCeti.Perfectoid

namespace Finset

open TauCeti.Huber TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))]

open scoped Classical in
/-- If a finite subset `T` of `B♭` contains a unit, then the sharp images of elements of `T`
generate the unit ideal of `B`. -/
theorem span_image_uniformTilt_coeff_zero_eq_top_of_exists_isUnit
    (T : Finset (uniformTilt p B)) (hT : ∃ f ∈ T, IsUnit f) :
    Ideal.span ((T.image (uniformTilt.coeff p B 0) : Finset B) : Set B) = ⊤ := by
  obtain ⟨f, hfT, hf⟩ := hT
  refine Ideal.eq_top_of_isUnit_mem _ ?_ (uniformTilt.isUnit_iff_coeff_zero.mp hf)
  exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hfT))

open scoped Classical in
/-- If a finite subset `T` of `B♭` contains a unit, then the sharp images `T♯` generate an open
ideal of `B`. -/
theorem isOpen_span_image_uniformTilt_coeff_zero_of_exists_isUnit
    (T : Finset (uniformTilt p B)) (hT : ∃ f ∈ T, IsUnit f) :
    IsOpen
      ((Ideal.span ((T.image (uniformTilt.coeff p B 0) : Finset B) : Set B) : Ideal B) :
        Set B) := by
  rw [T.span_image_uniformTilt_coeff_zero_eq_top_of_exists_isUnit hT]
  exact isOpen_univ

end Finset
