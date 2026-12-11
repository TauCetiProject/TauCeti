/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Free.BasisModification.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The image of the basis-modification map of a free pro-`p` group

Let `F` be the free pro-`p` group on the finite ordered type `X`, let `ρ ∈ gr_1(F)` be a
relator class and let `m ≥ 1`. The basis-modification map `δ_ρ` sends a family of corrections in
`gr_m(F)` to the change it induces on `ρ` in `gr_{m+1}(F)`. Write `c_i` for the power coefficients
of `ρ`, `ξ_i` for the generator classes and `∂_i ρ` for the partial derivatives.

The image of `δ` is the subspace of `gr_{m+1}(F)` that the successive-approximation arguments of
the classification of Demushkin groups compare with `gr_{m+1}(F)`; there `m + 1` is the modulus of
the normal-form congruence, and the classes `ω_i` are the level-`m` basis corrections.

Assume that the partial derivatives span `gr_0(F)`. If all `c_i = 0`, then `Im δ_ρ` is the span of
the brackets `[gr_m(F), gr_0(F)]` and `gr_{m+1}(F) = Im δ_ρ + T_{m+1}(ρ)` for every
`m ≥ 1`, the tail being spanned by all the `π^{m+1} ξ_i`, so `Im δ_ρ` consists of the classes of
elements of `λ_{m+1}(F)` all of whose exponent sums are divisible by `p ^ (m + 2)`; and if `p` is
odd and some `c_i ≠ 0`, then `gr_{m+1}(F) = Im δ_ρ` for every `m ≥ 1`. The first case is that of
the relators `x₁^q (x₁, x₂) (x₃, x₄) ⋯` with `q ≠ p`, whose `p`-power part lies in `λ_2(F)`, and
the second that of `x₁^p (x₁, x₂) (x₃, x₄) ⋯` at odd `p`. Both rest on the spanning of
`gr_{m+1}(F)` by `π gr_m(F)` and `[gr_m(F), gr_0(F)]` and on the naturality `π ∘ δ_ρ = δ_ρ ∘ π`,
which carries the image of `δ_ρ` in degree `m` into its image in degree `m + 1`. For `p = 2` and a
class with a `p`-power part the odd-`p` argument breaks down at the degree-zero defect of `π`. It
survives when some generator class `ξ_{i₁}` has the column `B_ρ(χ_i, χ_{i₁})` of the degree-one
form at its coordinate character equal to the vector `c_i` of `2`-power coefficients: then
`gr_{m+1}(F) = Im δ_ρ + ⟨π^{m+1} ξ_i : i ≠ i₁⟩`. The key membership is
`ψ(y) • π v + [v, y] ∈ Im δ_ρ` for `ψ` the coordinate at `ξ_{i₁}`, which makes every bracket
`[v, y]` available once `π v` is, and the degree-zero defect of `π` is absorbed by the brackets
`[[ξ_a, y], ξ_a]` with `a ≠ i₁`. For the dyadic relators `x₁² x₂^{2^f} (x₂, x₃) ⋯` of odd rank,
`x₁` carries the `2`-power part, `ξ₁` occurs in no bracket and `i₁` is the index of `x₁`, so the
span is the tail `T_{m+1}(ρ)` and the level `f` is the free parameter it accounts for. For the
even-rank relators `x₁^{2+α} (x₁, x₂) x₃^{2^f} ⋯`, `x₁` carries the `2`-power part and `i₁` is the
index of its bracket partner `x₂`, so the spanning powers include `π^{m+1} ξ₁` although `c₁ ≠ 0`,
and exclude `π^{m+1} ξ₂`.

## Main results

* `TauCeti.freeProP.range_basisModificationDelta_eq_span_of_repr_inl_eq_zero`,
  `TauCeti.freeProP.range_basisModificationDelta_sup_basisModificationTail_eq_top`: for a class
  without `p`-power part whose derivatives span `gr_0(F)`, `Im δ_ρ = [gr_m(F), gr_0(F)]` and
  `gr_{m+1}(F) = Im δ_ρ + T_{m+1}(ρ)`.
* `TauCeti.freeProP.gradedMk_mem_range_basisModificationDelta_iff`: for a class without `p`-power
  part whose derivatives span `gr_0(F)`, the class of `z ∈ λ_{m+1}(F)` lies in `Im δ_ρ` if and only
  if `p ^ (m + 2)` divides every exponent sum of `z`; so `Im δ_ρ` is the kernel of the map to
  `gr_{m+1}(F^{ab})`.
* `TauCeti.freeProP.range_basisModificationDelta_eq_top_of_odd`: for odd `p` and a class with a
  `p`-power part whose derivatives span `gr_0(F)`, `gr_{m+1}(F) = Im δ_ρ`.
* `TauCeti.freeProP.range_basisModificationDelta_sup_gradedPowIterSpan_compl_eq_top_two`: for
  `p = 2` and a class whose derivatives span `gr_0(F)`, and a generator class `ξ_{i₁}` whose
  column `B_ρ(χ_i, χ_{i₁})` of the degree-one form is the vector of `2`-power coefficients of the
  class, `gr_{m+1}(F) = Im δ_ρ + ⟨π^{m+1} ξ_i : i ≠ i₁⟩`; for a class whose `2`-power part sits
  on a single generator `x_{i₁}` not occurring in the brackets, this is
  `gr_{m+1}(F) = Im δ_ρ + T_{m+1}(ρ)`.

## References

* J. Labute, *Classification of Demushkin groups*, Canadian J. Math. 19 (1967), §3,
  Proposition 5 and the proof of Theorem 3.
-/

public section

namespace TauCeti.freeProP

open Subgroup Submodule
open scoped commutatorElement

universe u

variable {p : ℕ} {X : Type u} {m : ℕ}

section Span

variable [Fact p.Prime] [Finite X] [LinearOrder X]

/-- **`π` carries the image-plus-span sum to the next level**: above degree zero it preserves
the image of `δ_ρ` and maps the span of the `p`-power classes over `S` in degree `m + 1` onto the
span in degree `m + 2`. -/
theorem gradedPow_mem_range_basisModificationDelta_sup_gradedPowIterSpan (hm : 1 ≤ m)
    {ρ : gradedPiece p (freeProP p X) 1} {S : Set X} {v : gradedPiece p (freeProP p X) (m + 1)}
    (hv : v ∈ LinearMap.range (basisModificationDelta p X hm ρ) ⊔
      gradedPowIterSpan p X S (m + 1)) :
    gradedPow p (freeProP p X) (m + 1) v ∈
      LinearMap.range (basisModificationDelta p X (by omega) ρ) ⊔
        gradedPowIterSpan p X S (m + 1 + 1) := by
  obtain ⟨_, ⟨w, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.mp hv
  rw [gradedPow_add_of_one_le (by omega), gradedPow_basisModificationDelta]
  refine add_mem (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right ?_)
  rw [gradedPowIterSpan_succ S (by omega : 1 ≤ m + 1)]
  have h := Submodule.mem_map_of_mem
    (f := (gradedPowAddMonoidHom p (freeProP p X) (by omega : 1 ≤ m + 1)).toZModLinearMap p) ht
  rwa [AddMonoidHom.coe_toZModLinearMap, gradedPowAddMonoidHom_apply] at h

/-- **`π` carries the image-plus-tail sum to the next level**: above degree zero it preserves
the image of `δ_ρ` and maps `T_{m+1}(ρ)` onto `T_{m+2}(ρ)`. -/
theorem gradedPow_mem_range_basisModificationDelta_sup_basisModificationTail (hm : 1 ≤ m)
    {ρ : gradedPiece p (freeProP p X) 1} {v : gradedPiece p (freeProP p X) (m + 1)}
    (hv : v ∈ LinearMap.range (basisModificationDelta p X hm ρ) ⊔
      basisModificationTail p X ρ (m + 1)) :
    gradedPow p (freeProP p X) (m + 1) v ∈
      LinearMap.range (basisModificationDelta p X (by omega) ρ) ⊔
        basisModificationTail p X ρ (m + 1 + 1) := by
  rw [basisModificationTail_def] at hv ⊢
  exact gradedPow_mem_range_basisModificationDelta_sup_gradedPowIterSpan hm hv

/-- **Brackets with the span of the partial derivatives lie in the image of `δ_ρ`** when `ρ` has no
`p`-power part: for `v ∈ gr_m(F)` and `y = Σ_i b_i ∂_i ρ`, the
family `b • v` has `δ_ρ(b • v) = [v, y]`. -/
theorem gradedBracket_mem_range_basisModificationDelta (hm : 1 ≤ m)
    {ρ : gradedPiece p (freeProP p X) 1}
    (hc : ∀ i, (degreeOneBasis p X).repr ρ (Sum.inl i) = 0) (v : gradedPiece p (freeProP p X) m)
    {y : gradedPiece p (freeProP p X) 0}
    (hy : y ∈ span (ZMod p) (Set.range fun i ↦ degreeOneDeriv p X i ρ)) :
    gradedBracket p (freeProP p X) m 0 v y ∈ LinearMap.range (basisModificationDelta p X hm ρ) := by
  cases nonempty_fintype X
  obtain ⟨b, hb⟩ := (mem_span_range_iff_exists_fun (ZMod p)).mp hy
  refine ⟨fun i ↦ b i • v, ?_⟩
  rw [basisModificationDelta_smul, hb]
  simp only [hc, mul_zero, Finset.sum_const_zero, zero_smul, zero_add]

/-- **The image of `δ_ρ` for a relator without `p`-power part** is the span of the brackets
`[v, y]` with `v ∈ gr_m(F)` and `y ∈ gr_0(F)`, provided the partial derivatives `∂_i ρ` span
`gr_0(F)`. -/
theorem range_basisModificationDelta_eq_span_of_repr_inl_eq_zero (hm : 1 ≤ m)
    {ρ : gradedPiece p (freeProP p X) 1}
    (hρ : span (ZMod p) (Set.range fun i ↦ degreeOneDeriv p X i ρ) = ⊤)
    (hc : ∀ i, (degreeOneBasis p X).repr ρ (Sum.inl i) = 0) :
    LinearMap.range (basisModificationDelta p X hm ρ) =
      span (ZMod p) (Set.range
        fun vy : gradedPiece p (freeProP p X) m × gradedPiece p (freeProP p X) 0 ↦
          gradedBracket p (freeProP p X) m 0 vy.1 vy.2) := by
  cases nonempty_fintype X
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    rw [basisModificationDelta_eq_gradedPow_add_sum]
    simp only [hc, zero_smul, Finset.sum_const_zero, gradedPow_zero, zero_add]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ?_
    exact ⟨(v i, degreeOneDeriv p X i ρ), rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨⟨v, y⟩, rfl⟩
    exact gradedBracket_mem_range_basisModificationDelta hm hc v (hρ ▸ Submodule.mem_top)

/-- **The span statement for a relator without `p`-power part**: if `ρ ∈ gr_1(F)` has all
coefficients `c_i` of `π ξ_i` equal to zero and its partial derivatives `∂_i ρ` span `gr_0(F)`, then
for every `m ≥ 1`
  `gr_{m+1}(F) = Im δ_ρ + T_{m+1}(ρ)`,
where the tail `T_{m+1}(ρ)` is spanned by the `p`-powers `π^{m+1} ξ_i` of all the generator
classes. The image of `δ_ρ` is the span of the brackets `[gr_m(F), gr_0(F)]`, and the tail
accounts for the `p`-powers: `π` carries `Im δ_ρ` in degree `m` into `Im δ_ρ` in degree `m + 1` and
`T_{m+1}(ρ)` onto `T_{m+2}(ρ)`. This is the case of the Demushkin relators
`x₁^q (x₁, x₂) (x₃, x₄) ⋯` with `q ≠ p`, where the `p`-power part of the relator lies in `λ_2(F)`
and is not seen by `gr_1(F)`. -/
theorem range_basisModificationDelta_sup_basisModificationTail_eq_top (hm : 1 ≤ m)
    {ρ : gradedPiece p (freeProP p X) 1}
    (hρ : span (ZMod p) (Set.range fun i ↦ degreeOneDeriv p X i ρ) = ⊤)
    (hc : ∀ i, (degreeOneBasis p X).repr ρ (Sum.inl i) = 0) :
    LinearMap.range (basisModificationDelta p X hm ρ) ⊔ basisModificationTail p X ρ (m + 1) =
      ⊤ := by
  have hbr {k : ℕ} (hk : 1 ≤ k) (v : gradedPiece p (freeProP p X) k)
      (y : gradedPiece p (freeProP p X) 0) :=
    gradedBracket_mem_range_basisModificationDelta hk hc v (y := y) (hρ ▸ Submodule.mem_top)
  cases nonempty_fintype X
  have hopen (k : ℕ) :
      IsOpen (pLowerCentralSeries p (freeProP p X) k : Set (freeProP p X)) :=
    (isTopologicallyFinitelyGenerated_freeProP p X).isOpen_pLowerCentralSeries Fact.out k
  induction m, hm using Nat.le_induction with
  | base =>
    refine eq_top_of_forall_gradedPow_mem_of_forall_gradedBracket_mem (hopen 3) (fun v ↦ ?_)
      fun v y ↦
        Submodule.mem_sup_left (hbr le_rfl v y)
    -- `gr_1(F)` is spanned by the `π ξ_i` and the `[ξ_j, ξ_k]`, and `π` is linear on it.
    refine forall_gradedPow_mem_of_span_eq_top le_rfl
      (span_range_degreeOneFamily_of_eq_top p X) ?_ v
    rintro _ ⟨k, rfl⟩
    rcases k with i | jk
    · -- `π (π ξ_i) = π² ξ_i` lies in the tail, since `c_i = 0`.
      rw [degreeOneFamily_inl]
      exact Submodule.mem_sup_right
        (by simpa using gradedPowIter_mem_basisModificationTail (hc i) 2)
    · -- `π [ξ_j, ξ_k] = [π ξ_j, ξ_k] + (p choose 2) • [[ξ_j, ξ_k], ξ_j]` is a sum of brackets.
      rw [degreeOneFamily_inr, gradedPow_gradedBracket_zero_zero]
      exact Submodule.mem_sup_left
        (add_mem (hbr le_rfl _ _)
          (nsmul_mem (hbr le_rfl _ _) _))
  | succ m hm ih =>
    refine eq_top_of_forall_gradedPow_mem_of_forall_gradedBracket_mem (hopen (m + 1 + 1 + 1))
      (fun v ↦ ?_) fun v y ↦
        Submodule.mem_sup_left (hbr (by omega) v y)
    exact gradedPow_mem_range_basisModificationDelta_sup_basisModificationTail hm
      (ih ▸ Submodule.mem_top)

/-! ### The image of `δ` and the exponent sums

For a class `ρ` without `p`-power part the image of `δ_ρ` is spanned by brackets, so every
continuous homomorphism to a commutative group kills it, while the tail `T_{m+1}(ρ)` is spanned by
the `p`-powers `π^{m+1} ξ_i`, which the exponent sums modulo `p ^ (m + 2)` separate
(`TauCeti.freeProP.exponentSumZModPow`). The decomposition `gr_{m+1}(F) = Im δ_ρ + T_{m+1}(ρ)`
therefore identifies `Im δ_ρ` with the classes killed by every exponent sum modulo `p ^ (m + 2)`. -/

/-- **A continuous homomorphism to a commutative group kills the image of `δ_ρ`** when `ρ` has no
`p`-power part: `δ_ρ(v)` is then a sum of brackets, and brackets vanish in a commutative group. -/
theorem gradedMap_basisModificationDelta_eq_zero {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [IsMulCommutative H] (f : freeProP p X →* H) (hf : Continuous f)
    (hm : 1 ≤ m) {ρ : gradedPiece p (freeProP p X) 1}
    (hc : ∀ i, (degreeOneBasis p X).repr ρ (Sum.inl i) = 0)
    (v : X → gradedPiece p (freeProP p X) m) :
    gradedMap p f hf (m + 1) (basisModificationDelta p X hm ρ v) = 0 := by
  cases nonempty_fintype X
  rw [basisModificationDelta_eq_gradedPow_add_sum]
  simp only [hc, zero_smul, Finset.sum_const_zero, gradedPow_zero, zero_add, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h := gradedMap_gradedBracket f hf (v i) (degreeOneDeriv p X i ρ)
  rw [gradedBracket_eq_zero_of_isMulCommutative (G := H)] at h
  exact h

/-- **The image of `δ_ρ` through the exponent sums**: if `ρ ∈ gr_1(F)` has no `p`-power part and
its partial derivatives `∂_i ρ` span `gr_0(F)`, then for `m ≥ 1` the class in `gr_{m+1}(F)` of
`z ∈ λ_{m+1}(F)` lies in `Im δ_ρ` if and only if `p ^ (m + 2)` divides every exponent sum of `z`.
So `Im δ_ρ` is the kernel of the map `gr_{m+1}(F) → gr_{m+1}(F^{ab})` induced by the
abelianization, the complement of the tail `T_{m+1}(ρ)` in
`TauCeti.freeProP.range_basisModificationDelta_sup_basisModificationTail_eq_top`. This is the span
statement for the relators `x₁^q (x₁, x₂) (x₃, x₄) ⋯` with `q ≠ p`: a discrepancy between two
such relators whose exponent sums agree modulo `p ^ (m + 2)` is absorbed by a level-`m` basis
modification. -/
theorem gradedMk_mem_range_basisModificationDelta_iff (hm : 1 ≤ m)
    {ρ : gradedPiece p (freeProP p X) 1}
    (hρ : span (ZMod p) (Set.range fun i ↦ degreeOneDeriv p X i ρ) = ⊤)
    (hc : ∀ i, (degreeOneBasis p X).repr ρ (Sum.inl i) = 0)
    (z : pLowerCentralSeries p (freeProP p X) (m + 1)) :
    gradedMk p (freeProP p X) (m + 1) z ∈ LinearMap.range (basisModificationDelta p X hm ρ) ↔
      ∀ i, (p : ℤ_[p]) ^ (m + 2) ∣ (exponentSum p X (z : freeProP p X)).toAdd i := by
  classical
  cases nonempty_fintype X
  constructor
  · rintro ⟨v, hv⟩ i
    have h := gradedMap_exponentSumZModPow_gradedMk_eq_zero_iff i z
    rw [← hv, gradedMap_basisModificationDelta_eq_zero _ _ hm hc] at h
    exact h.mp rfl
  · intro hz
    have hmem : gradedMk p (freeProP p X) (m + 1) z ∈
        LinearMap.range (basisModificationDelta p X hm ρ) ⊔
          basisModificationTail p X ρ (m + 1) := by
      rw [range_basisModificationDelta_sup_basisModificationTail_eq_top hm hρ hc]
      exact Submodule.mem_top
    obtain ⟨_, ⟨v, rfl⟩, t, ht, hdt⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨c, rfl⟩ := mem_basisModificationTail_iff.mp ht
    -- Every coefficient of the tail vanishes: the character of the `i`-th exponent sum modulo
    -- `p ^ (m + 2)` kills the class of `z` and the image of `δ_ρ`, and it reads off the
    -- coefficient of `π^{m+1} ξ_i`.
    suffices hc0 : ∀ i, c i = 0 by
      rw [← hdt]
      simp [hc0]
    intro i
    have h := congrArg ((gradedMap p (exponentSumZModPow p X (m + 1 + 1) (i : X)).toMonoidHom
      (exponentSumZModPow p X (m + 1 + 1) (i : X)).continuous (m + 1)).toZModLinearMap p) hdt
    rw [map_add, map_sum] at h
    simp only [map_smul] at h
    simp only [AddMonoidHom.coe_toZModLinearMap] at h
    rw [(gradedMap_exponentSumZModPow_gradedMk_eq_zero_iff (i : X) z).mpr (hz i),
      gradedMap_basisModificationDelta_eq_zero _ _ hm hc, zero_add,
      Finset.sum_eq_single i (fun j _ hj ↦ by
        rw [gradedMap_exponentSumZModPow_gradedPowIter_gradedMkZero_of_of_ne _
          fun h' ↦ hj (Subtype.ext h'), smul_zero]) (by simp)] at h
    exact (smul_eq_zero_iff_left
      (gradedMap_exponentSumZModPow_gradedPowIter_gradedMkZero_of_self_ne_zero _ _)).mp h

/-- **A class of the closed commutator subgroup lies in the image of `δ_ρ`**: for `ρ` without
`p`-power part and with spanning partial derivatives, the class in `gr_{m+1}(F)` of an element of
`λ_{m+1}(F)` lying in the closure of the commutator subgroup is in `Im δ_ρ`. This is the form used
for the relators `(x₁, x₂) (x₃, x₄) ⋯` with `q = 0`, whose discrepancies have trivial exponent
sums. -/
theorem gradedMk_mem_range_basisModificationDelta_of_mem_topologicalClosure_commutator
    (hm : 1 ≤ m) {ρ : gradedPiece p (freeProP p X) 1}
    (hρ : span (ZMod p) (Set.range fun i ↦ degreeOneDeriv p X i ρ) = ⊤)
    (hc : ∀ i, (degreeOneBasis p X).repr ρ (Sum.inl i) = 0)
    (z : pLowerCentralSeries p (freeProP p X) (m + 1))
    (hz : (z : freeProP p X) ∈ (commutator (freeProP p X)).topologicalClosure) :
    gradedMk p (freeProP p X) (m + 1) z ∈ LinearMap.range (basisModificationDelta p X hm ρ) := by
  rw [← exponentSum_eq_one_iff] at hz
  rw [gradedMk_mem_range_basisModificationDelta_iff hm hρ hc]
  intro i
  rw [hz, toAdd_one, Pi.zero_apply]
  exact dvd_zero _

section OddPow

variable {ρ : gradedPiece p (freeProP p X) 1}
  (φ : gradedPiece p (freeProP p X) 0 →ₗ[ZMod p] ZMod p) {y₀ : gradedPiece p (freeProP p X) 0}
  (hy₀ : φ y₀ = 1)
  (hkey : ∀ (m : ℕ) (hm : 1 ≤ m) (v : gradedPiece p (freeProP p X) m)
    (y : gradedPiece p (freeProP p X) 0),
    φ y • gradedPow p (freeProP p X) m v + gradedBracket p (freeProP p X) m 0 v y ∈
      LinearMap.range (basisModificationDelta p X hm ρ))
include hy₀ hkey

/-- Brackets with an element `y - φ(y) y₀` of the kernel of `φ` lie in the image of `δ_ρ`. -/
private theorem gradedBracket_sub_smul_mem_range_basisModificationDelta (hm : 1 ≤ m)
    (v : gradedPiece p (freeProP p X) m) (y : gradedPiece p (freeProP p X) 0) :
    gradedBracket p (freeProP p X) m 0 v (y - φ y • y₀) ∈
      LinearMap.range (basisModificationDelta p X hm ρ) := by
  have h := hkey m hm v (y - φ y • y₀)
  rwa [map_sub, map_smul, hy₀, smul_eq_mul, mul_one, sub_self, zero_smul, zero_add] at h

/-- Once `π v` lies in the image of `δ_ρ`, so does every bracket `[v, y]`. -/
private theorem gradedBracket_mem_range_basisModificationDelta_of_gradedPow_mem (hm : 1 ≤ m)
    (v : gradedPiece p (freeProP p X) m)
    (hv : gradedPow p (freeProP p X) m v ∈ LinearMap.range (basisModificationDelta p X hm ρ))
    (y : gradedPiece p (freeProP p X) 0) :
    gradedBracket p (freeProP p X) m 0 v y ∈
      LinearMap.range (basisModificationDelta p X hm ρ) := by
  have h₁ := gradedBracket_sub_smul_mem_range_basisModificationDelta φ hy₀ hkey hm v y
  have h₂ := hkey m hm v y₀
  rw [hy₀, one_smul] at h₂
  have e : gradedBracket p (freeProP p X) m 0 v y =
      gradedBracket p (freeProP p X) m 0 v (y - φ y • y₀) +
        φ y • ((gradedPow p (freeProP p X) m v + gradedBracket p (freeProP p X) m 0 v y₀) -
          gradedPow p (freeProP p X) m v) := by
    rw [add_sub_cancel_left]
    simp only [← gradedBracketLinear_apply, map_sub, map_smul, sub_add_cancel]
  rw [e]
  exact add_mem h₁ (Submodule.smul_mem _ _ (sub_mem h₂ hv))

/-- For odd `p`, `π v` lies in the image of `δ_ρ` for every `v ∈ gr_m(F)` with `m ≥ 1`, by
induction on `m`. -/
private theorem gradedPow_mem_range_basisModificationDelta_of_odd (hp : Odd p)
    (hm : 1 ≤ m) (v : gradedPiece p (freeProP p X) m) :
    gradedPow p (freeProP p X) m v ∈ LinearMap.range (basisModificationDelta p X hm ρ) := by
  cases nonempty_fintype X
  have hopen (k : ℕ) :
      IsOpen (pLowerCentralSeries p (freeProP p X) k : Set (freeProP p X)) :=
    (isTopologicallyFinitelyGenerated_freeProP p X).isOpen_pLowerCentralSeries Fact.out k
  have hbr (k : ℕ) (hk : 1 ≤ k) :=
    gradedBracket_mem_range_basisModificationDelta_of_gradedPow_mem φ hy₀ hkey (m := k) hk
  revert v
  induction m, hm using Nat.le_induction with
  | base =>
    -- `[π u, y₀] = π [u, y₀] = -π [y₀, u - φ(u) y₀] = -[π y₀, u - φ(u) y₀]` for `u ∈ gr_0(F)`.
    have hy₀u (u : gradedPiece p (freeProP p X) 0) :
        gradedBracket p (freeProP p X) 1 0 (gradedPow p (freeProP p X) 0 u) y₀ ∈
          LinearMap.range (basisModificationDelta p X le_rfl ρ) := by
      have hswap := gradedCast_gradedBracket_swap y₀ u
      rw [gradedCast_rfl] at hswap
      have e : gradedBracket p (freeProP p X) 0 0 y₀ (u - φ u • y₀) =
          gradedBracket p (freeProP p X) 0 0 y₀ u := by
        rw [map_sub, ← gradedBracketLinear_apply y₀ (φ u • y₀), map_smul,
          gradedBracketLinear_apply, gradedBracket_self, smul_zero, sub_zero]
      rw [← gradedPow_gradedBracket_left_zero_of_odd hp, hswap, ← e,
        gradedPow_neg, gradedPow_gradedBracket_left_zero_of_odd hp]
      exact neg_mem (gradedBracket_sub_smul_mem_range_basisModificationDelta φ hy₀ hkey le_rfl _ u)
    have hππ (u : gradedPiece p (freeProP p X) 0) :
        gradedPow p (freeProP p X) 1 (gradedPow p (freeProP p X) 0 u) ∈
          LinearMap.range (basisModificationDelta p X le_rfl ρ) := by
      have h := hkey 1 le_rfl (gradedPow p (freeProP p X) 0 u) y₀
      rw [hy₀, one_smul] at h
      simpa only [add_sub_cancel_right] using sub_mem h (hy₀u u)
    intro v
    refine forall_gradedPow_mem_of_span_eq_top le_rfl
      (span_range_gradedPow_union_range_gradedBracket_eq_top (hopen 2)) ?_ v
    rintro _ (⟨u, rfl⟩ | ⟨⟨u, y⟩, rfl⟩)
    · exact hππ u
    · rw [gradedPow_gradedBracket_left_zero_of_odd hp]
      exact hbr 1 le_rfl _ (hππ u) y
  | succ m hm ih =>
    have hππ (u : gradedPiece p (freeProP p X) m) :
        gradedPow p (freeProP p X) (m + 1) (gradedPow p (freeProP p X) m u) ∈
          LinearMap.range (basisModificationDelta p X (by omega) ρ) := by
      obtain ⟨w, hw⟩ := ih u
      rw [← hw, gradedPow_basisModificationDelta]
      exact ⟨_, rfl⟩
    intro v
    refine forall_gradedPow_mem_of_span_eq_top (by omega)
      (span_range_gradedPow_union_range_gradedBracket_eq_top (hopen (m + 1 + 1))) ?_ v
    rintro _ (⟨u, rfl⟩ | ⟨⟨u, y⟩, rfl⟩)
    · exact hππ u
    · rw [gradedPow_gradedBracket_left_zero hm]
      exact hbr (m + 1) (by omega) _ (hππ u) y

end OddPow

/-- The odd-`p` span statement, in the form in which it is proved: a linear functional `φ` on
`gr_0(F)` with a value `1` at `y₀` such that `φ(y) • π v + [v, y] ∈ Im δ_ρ` for every `v` and `y`
forces `Im δ_ρ = gr_{m+1}(F)` for every `m ≥ 1`. -/
private theorem range_basisModificationDelta_eq_top_of_forall_smul_gradedPow_add_mem (hp : Odd p)
    {ρ : gradedPiece p (freeProP p X) 1}
    (φ : gradedPiece p (freeProP p X) 0 →ₗ[ZMod p] ZMod p) {y₀ : gradedPiece p (freeProP p X) 0}
    (hy₀ : φ y₀ = 1)
    (hkey : ∀ (m : ℕ) (hm : 1 ≤ m) (v : gradedPiece p (freeProP p X) m)
      (y : gradedPiece p (freeProP p X) 0),
      φ y • gradedPow p (freeProP p X) m v + gradedBracket p (freeProP p X) m 0 v y ∈
        LinearMap.range (basisModificationDelta p X hm ρ))
    (hm : 1 ≤ m) : LinearMap.range (basisModificationDelta p X hm ρ) = ⊤ := by
  cases nonempty_fintype X
  have hopen (k : ℕ) :
      IsOpen (pLowerCentralSeries p (freeProP p X) k : Set (freeProP p X)) :=
    (isTopologicallyFinitelyGenerated_freeProP p X).isOpen_pLowerCentralSeries Fact.out k
  have hpow := gradedPow_mem_range_basisModificationDelta_of_odd φ hy₀ hkey hp hm
  exact eq_top_of_forall_gradedPow_mem_of_forall_gradedBracket_mem (hopen (m + 1 + 1))
    hpow fun v y ↦
      gradedBracket_mem_range_basisModificationDelta_of_gradedPow_mem φ hy₀ hkey hm v (hpow v) y

/-- **The span statement for odd `p` and a relator with a `p`-power part**: if `p` is odd,
`ρ ∈ gr_1(F)` has some coefficient `c_i` of `π ξ_i` nonzero and its partial derivatives `∂_i ρ`
span `gr_0(F)`, then `δ_ρ` is onto `gr_{m+1}(F)` for every `m ≥ 1`:
  `gr_{m+1}(F) = Im δ_ρ`.
This is the case of the Demushkin relators `x₁^p (x₁, x₂) (x₃, x₄) ⋯` at odd `p`. -/
theorem range_basisModificationDelta_eq_top_of_odd (hp : Odd p) (hm : 1 ≤ m)
    {ρ : gradedPiece p (freeProP p X) 1}
    (hρ : span (ZMod p) (Set.range fun i ↦ degreeOneDeriv p X i ρ) = ⊤)
    (hc : ∃ i, (degreeOneBasis p X).repr ρ (Sum.inl i) ≠ 0) :
    LinearMap.range (basisModificationDelta p X hm ρ) = ⊤ := by
  cases nonempty_fintype X
  -- The derivatives and the `p`-power coefficients as linear maps on `𝔽_p^X`.
  set D : (X → ZMod p) →ₗ[ZMod p] gradedPiece p (freeProP p X) 0 :=
    Fintype.linearCombination (ZMod p) fun i ↦ degreeOneDeriv p X i ρ with hD
  set c : (X → ZMod p) →ₗ[ZMod p] ZMod p :=
    Fintype.linearCombination (ZMod p) fun i ↦ (degreeOneBasis p X).repr ρ (Sum.inl i) with hcdef
  have hDtop : LinearMap.range D = ⊤ := by rw [hD, Fintype.range_linearCombination, hρ]
  have hδ (m : ℕ) (hm : 1 ≤ m) (b : X → ZMod p) (v : gradedPiece p (freeProP p X) m) :
      basisModificationDelta p X hm ρ (fun i ↦ b i • v) =
        c b • gradedPow p (freeProP p X) m v + gradedBracket p (freeProP p X) m 0 v (D b) := by
    rw [basisModificationDelta_smul, hcdef, hD, Fintype.linearCombination_apply,
      Fintype.linearCombination_apply]
    simp only [smul_eq_mul]
  -- The derivative map is onto between spaces of the same dimension, hence invertible.
  let := Module.Finite.of_basis (degreeZeroBasis p X)
  have hdim : Module.finrank (ZMod p) (X → ZMod p) =
      Module.finrank (ZMod p) (gradedPiece p (freeProP p X) 0) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_eq_card_basis (degreeZeroBasis p X)]
  have hsurj := LinearMap.range_eq_top.mp hDtop
  let e := LinearEquiv.ofBijective D
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj, hsurj⟩
  let s := e.symm.toLinearMap
  have hs (y) : D (s y) = y := e.apply_symm_apply y
  have hφ (b) : c b = (c ∘ₗ s) (D b) := congrArg c (e.symm_apply_apply b).symm
  obtain ⟨i, hi⟩ := hc
  have hne : (c ∘ₗ s) (D (Pi.single i 1)) ≠ 0 := by
    rw [← hφ, hcdef, Fintype.linearCombination_apply_single, one_smul]
    exact hi
  refine range_basisModificationDelta_eq_top_of_forall_smul_gradedPow_add_mem hp (c ∘ₗ s)
    (y₀ := ((c ∘ₗ s) (D (Pi.single i 1)))⁻¹ • D (Pi.single i 1)) ?_ (fun m hm v y ↦ ?_) hm
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne]
  · refine ⟨fun j ↦ s y j • v, ?_⟩
    rw [hδ, hφ, hs]

end Span

/-! ### The dyadic span statements -/

section DyadicSpan

variable [Finite X] [LinearOrder X]

-- Preferring the ring path keeps a single additive structure on `ZMod 2`, so that the continuous
-- dual is an additive group over the module structure of `ZMod 2` on itself.
attribute [local instance 2000] Ring.toAddCommGroup

/-- The membership behind the dyadic span statements: if the column `B_ρ(χ_i, χ_{i₁})` of the
degree-one form of `ρ` at the coordinate character `χ_{i₁}` is the vector `c_i` of `2`-power
coefficients of `ρ`, then `ψ(y) • π v + [v, y] ∈ Im δ_ρ`, for `y` in the derivative span, where
`ψ(y)` is its coordinate at `ξ_{i₁}`. -/
private theorem repr_smul_gradedPow_add_gradedBracket_mem_range_two (hm : 1 ≤ m)
    {ρ : gradedPiece 2 (freeProP 2 X) 1} {i₁ : X}
    (hcol : ∀ i, degreeOneForm ρ (dualBasis 2 X i) (dualBasis 2 X i₁) =
      (degreeOneBasis 2 X).repr ρ (Sum.inl i))
    (v : gradedPiece 2 (freeProP 2 X) m) {y : gradedPiece 2 (freeProP 2 X) 0}
    (hy : y ∈ span (ZMod 2) (Set.range fun i ↦ degreeOneDeriv 2 X i ρ)) :
    (degreeZeroBasis 2 X).repr y i₁ • gradedPow 2 (freeProP 2 X) m v +
        gradedBracket 2 (freeProP 2 X) m 0 v y ∈
      LinearMap.range (basisModificationDelta 2 X hm ρ) := by
  cases nonempty_fintype X
  obtain ⟨b, hb⟩ := (mem_span_range_iff_exists_fun (ZMod 2)).mp hy
  refine ⟨fun i ↦ b i • v, ?_⟩
  rw [basisModificationDelta_smul, hb]
  congr 2
  -- `Σ_i b_i c_i = Σ_i b_i ψ(∂_i ρ)`, termwise: `ψ(∂_i ρ)` is the entry `B_ρ(χ_i, χ_{i₁})` of the
  -- degree-one form, which is `c_i`.
  rw [← hb, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, degreeZeroBasis_repr_degreeOneDeriv, hcol i]

section DyadicPow

variable {ρ : gradedPiece 2 (freeProP 2 X) 1} {i₁ : X}
  (hkey : ∀ (m : ℕ) (hm : 1 ≤ m) (v : gradedPiece 2 (freeProP 2 X) m)
    (y : gradedPiece 2 (freeProP 2 X) 0),
    (degreeZeroBasis 2 X).repr y i₁ • gradedPow 2 (freeProP 2 X) m v +
        gradedBracket 2 (freeProP 2 X) m 0 v y ∈
      LinearMap.range (basisModificationDelta 2 X hm ρ))
include hkey

/-- Under `hkey`, if `π v` lies in `Im δ_ρ ⊔ gradedPowIterSpan {i₁}ᶜ (m + 1)`, then so does every
bracket `[v, y]` with `y ∈ gr_0(F)`. Indeed `hkey` says that, modulo `Im δ_ρ`, the bracket `[v, y]`
is `-ψ(y) • π v`, where `ψ(y)` is the coordinate of `y` at `ξ_{i₁}`. -/
private theorem gradedBracket_mem_range_sup_gradedPowIterSpan_of_gradedPow_mem (hm : 1 ≤ m)
    (v : gradedPiece 2 (freeProP 2 X) m)
    (hv : gradedPow 2 (freeProP 2 X) m v ∈
      LinearMap.range (basisModificationDelta 2 X hm ρ) ⊔ gradedPowIterSpan 2 X {i₁}ᶜ (m + 1))
    (y : gradedPiece 2 (freeProP 2 X) 0) :
    gradedBracket 2 (freeProP 2 X) m 0 v y ∈
      LinearMap.range (basisModificationDelta 2 X hm ρ) ⊔
        gradedPowIterSpan 2 X {i₁}ᶜ (m + 1) := by
  rw [← add_sub_cancel_left ((degreeZeroBasis 2 X).repr y i₁ • gradedPow 2 (freeProP 2 X) m v)
    (gradedBracket 2 (freeProP 2 X) m 0 v y)]
  exact sub_mem (Submodule.mem_sup_left (hkey m hm v y)) (Submodule.smul_mem _ _ hv)

/-- Under `hkey`, for `a ≠ i₁` and `y ∈ gr_0(F)`, the element `π [ξ_a, y]` lies in the submodule
`Im δ_ρ ⊔ gradedPowIterSpan {i₁}ᶜ 2`.
Here `ψ` is the coordinate of `degreeZeroBasis` at `i₁`. The proof writes `π [ξ_a, y]` as
`[π ξ_a, y] + [[ξ_a, y], ξ_a]`: the second bracket lies in `Im δ_ρ` since `ψ(ξ_a) = 0`, and the
first is `-ψ(y) • π² ξ_a` modulo `Im δ_ρ`, with `π² ξ_a` in the span since `a ≠ i₁`. -/
private theorem gradedPow_gradedBracket_mem_range_sup_gradedPowIterSpan_of_ne (a : X)
    (ha : a ≠ i₁) (y : gradedPiece 2 (freeProP 2 X) 0) :
    gradedPow 2 (freeProP 2 X) 1 (gradedBracket 2 (freeProP 2 X) 0 0
        (gradedMkZero 2 (freeProP 2 X) (of a)) y) ∈
      LinearMap.range (basisModificationDelta 2 X le_rfl ρ) ⊔
        gradedPowIterSpan 2 X {i₁}ᶜ (1 + 1) := by
  have hspan := (gradedPowIter_mem_gradedPowIterSpan_iff (p := 2) (j := 2)).2
    (Set.mem_compl_singleton_iff.2 ha)
  simp only [gradedPowIter_succ, gradedPowIter_zero] at hspan
  have h₂ := hkey 1 le_rfl (gradedBracket 2 (freeProP 2 X) 0 0
    (gradedMkZero 2 (freeProP 2 X) (of a)) y) (gradedMkZero 2 (freeProP 2 X) (of a))
  rw [degreeZeroBasis_repr_gradedMkZero, ite_eq_right ha, zero_smul, zero_add] at h₂
  rw [gradedPow_gradedBracket_zero_zero]
  refine add_mem (gradedBracket_mem_range_sup_gradedPowIterSpan_of_gradedPow_mem hkey le_rfl _
    (Submodule.mem_sup_right hspan) y) (nsmul_mem (Submodule.mem_sup_left h₂) _)

/-- Under `hkey`, `π v` lies in `Im δ_ρ ⊔ gradedPowIterSpan {i₁}ᶜ 2` for every `v ∈ gr_1(F)`.
The proof uses that `gr_1(F)` is spanned by the `π ξ_i` and the `[ξ_j, ξ_k]`, and that `π` is linear
on it. -/
private theorem gradedPow_mem_range_sup_gradedPowIterSpan_one
    (v : gradedPiece 2 (freeProP 2 X) 1) :
    gradedPow 2 (freeProP 2 X) 1 v ∈
      LinearMap.range (basisModificationDelta 2 X le_rfl ρ) ⊔
        gradedPowIterSpan 2 X {i₁}ᶜ (1 + 1) := by
  refine forall_gradedPow_mem_of_span_eq_top le_rfl
    (span_range_degreeOneFamily_of_eq_top 2 X) ?_ v
  rintro _ ⟨k, rfl⟩
  rcases k with i | ⟨⟨j, k⟩, hjk⟩
  · rw [degreeOneFamily_inl]
    by_cases hi : i = i₁
    · -- `π² ξ_{i₁} = π² ξ_{i₁} + [π ξ_{i₁}, ξ_{i₁}]` lies in `Im δ_ρ`, since `ψ(ξ_{i₁}) = 1`.
      have h := hkey 1 le_rfl (gradedPow 2 (freeProP 2 X) 0
        (gradedMkZero 2 (freeProP 2 X) (of i))) (gradedMkZero 2 (freeProP 2 X) (of i))
      rw [degreeZeroBasis_repr_gradedMkZero, ite_eq_left hi, one_smul,
        gradedBracket_gradedPow_self, add_zero] at h
      exact Submodule.mem_sup_left h
    · -- `π² ξ_i` lies in the span, since `i ≠ i₁`.
      have hspan := (gradedPowIter_mem_gradedPowIterSpan_iff (p := 2) (j := 2)).2
        (Set.mem_compl_singleton_iff.2 hi)
      simp only [gradedPowIter_succ, gradedPowIter_zero] at hspan
      exact Submodule.mem_sup_right hspan
  · rw [degreeOneFamily_inr]
    dsimp only
    by_cases hj : j = i₁
    · -- `[ξ_{i₁}, ξ_k] = -[ξ_k, ξ_{i₁}]` with `k ≠ i₁`.
      have hk : k ≠ i₁ := hj ▸ hjk.ne'
      have hswap := gradedCast_gradedBracket_swap (gradedMkZero 2 (freeProP 2 X) (of j))
        (gradedMkZero 2 (freeProP 2 X) (of k))
      rw [gradedCast_rfl] at hswap
      rw [← neg_neg (gradedBracket 2 (freeProP 2 X) 0 0 _ _), ← hswap,
        gradedPow_neg]
      exact neg_mem (gradedPow_gradedBracket_mem_range_sup_gradedPowIterSpan_of_ne hkey k hk _)
    · exact gradedPow_gradedBracket_mem_range_sup_gradedPowIterSpan_of_ne hkey j hj _

end DyadicPow

/-- **The dyadic span statement** (Labute, Proposition 5, the cases `q = 2`): let `ρ ∈ gr_1(F)`,
for `F` free pro-`2`, have its partial derivatives `∂_i ρ` spanning `gr_0(F)`, and let `ξ_{i₁}` be
a generator class such that the column `B_ρ(χ_i, χ_{i₁})` of the degree-one form of `ρ` at its
coordinate character is the vector `c_i` of coefficients of the `π ξ_i` in `ρ`. Then for every
`m ≥ 1`
  `gr_{m+1}(F) = Im δ_ρ + ⟨π^{m+1} ξ_i : i ≠ i₁⟩`.
Two cases occur among the dyadic Demushkin relators, in both of which `x₁` is the only generator
with `c_i ≠ 0`. For `x₁² x₂^{2^f} (x₂, x₃) ⋯ (x_{n-1}, x_n)` of odd rank, with `f ≥ 2`, whose
class is `π ξ₁ + [ξ₂, ξ₃] + ⋯`, the generator `x₁` occurs in no bracket, `χ₁` is orthogonal to the
other coordinate characters with `B_ρ(χ₁, χ₁) = c₁`, and `i₁` is the index of `x₁`. For
`x₁^{2+α} (x₁, x₂) x₃^{2^f} (x₃, x₄) ⋯` of even rank, with `4 ∣ α` and `f ≥ 2`, whose class is
`π ξ₁ + [ξ₁, ξ₂] + [ξ₃, ξ₄] + ⋯`, the character `χ₂` of the bracket partner `x₂` pairs only with
`χ₁`, with `B_ρ(χ₁, χ₂) = c₁`, and `i₁` is the index of `x₂`, so the spanning powers include
`π^{m+1} ξ₁` although `c₁ ≠ 0`, and exclude `π^{m+1} ξ₂`. -/
theorem range_basisModificationDelta_sup_gradedPowIterSpan_compl_eq_top_two (hm : 1 ≤ m)
    {ρ : gradedPiece 2 (freeProP 2 X) 1}
    (hρ : span (ZMod 2) (Set.range fun i ↦ degreeOneDeriv 2 X i ρ) = ⊤) {i₁ : X}
    (hcol : ∀ i, degreeOneForm ρ (dualBasis 2 X i) (dualBasis 2 X i₁) =
      (degreeOneBasis 2 X).repr ρ (Sum.inl i)) :
    LinearMap.range (basisModificationDelta 2 X hm ρ) ⊔ gradedPowIterSpan 2 X {i₁}ᶜ (m + 1) =
      ⊤ := by
  have hopen (k : ℕ) :
      IsOpen (pLowerCentralSeries 2 (freeProP 2 X) k : Set (freeProP 2 X)) :=
    (isTopologicallyFinitelyGenerated_freeProP 2 X).isOpen_pLowerCentralSeries Nat.prime_two k
  have hkey (k : ℕ) (hk : 1 ≤ k) (v : gradedPiece 2 (freeProP 2 X) k)
      (y : gradedPiece 2 (freeProP 2 X) 0) :=
    repr_smul_gradedPow_add_gradedBracket_mem_range_two hk hcol v (y := y) (hρ ▸ Submodule.mem_top)
  -- `π v` lies in the sum for every `v ∈ gr_m(F)`, by induction on `m`.
  have hpow : ∀ (m : ℕ) (hm : 1 ≤ m) (v : gradedPiece 2 (freeProP 2 X) m),
      gradedPow 2 (freeProP 2 X) m v ∈
        LinearMap.range (basisModificationDelta 2 X hm ρ) ⊔
          gradedPowIterSpan 2 X {i₁}ᶜ (m + 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact gradedPow_mem_range_sup_gradedPowIterSpan_one hkey
    | succ m hm ih =>
      -- `v = δ_ρ(w) + t` with `t` in the span; `π` carries both summands into the next level.
      have htop : LinearMap.range (basisModificationDelta 2 X hm ρ) ⊔
          gradedPowIterSpan 2 X {i₁}ᶜ (m + 1) = ⊤ :=
        eq_top_of_forall_gradedPow_mem_of_forall_gradedBracket_mem (hopen (m + 1 + 1)) ih
          fun v y ↦
            gradedBracket_mem_range_sup_gradedPowIterSpan_of_gradedPow_mem hkey hm v (ih v) y
      intro v
      exact gradedPow_mem_range_basisModificationDelta_sup_gradedPowIterSpan hm
        (htop ▸ Submodule.mem_top)
  exact eq_top_of_forall_gradedPow_mem_of_forall_gradedBracket_mem (hopen (m + 1 + 1))
    (hpow m hm) fun v y ↦
      gradedBracket_mem_range_sup_gradedPowIterSpan_of_gradedPow_mem hkey hm v (hpow m hm v) y

end DyadicSpan

end TauCeti.freeProP
