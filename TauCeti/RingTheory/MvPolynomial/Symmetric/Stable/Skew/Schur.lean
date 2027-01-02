/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Skew
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.LittlewoodRichardson
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MurnaghanNakayama
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Pieri
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Corner.Skew
import TauCeti.Combinatorics.Young.Covers

/-!
# Skew Schur functions

For Young diagrams `μ` and `λ` of any sizes, the **skew Schur function** in the ring `Λ_R` of
symmetric functions is `s_(λ/μ) = s_μ^⊥ s_λ`, the image of the Schur function `s_λ` under the
skewing operator of `s_μ`, the adjoint of multiplication by `s_μ` for the Hall inner product. So
`s_(λ/μ)` is characterized by `⟨s_(λ/μ), f⟩ = ⟨s_λ, s_μ f⟩` for every `f`; its Schur coordinates
are the coefficients `⟨s_λ, s_μ s_ν⟩` of `s_λ` in the products `s_μ s_ν`, which by the
Littlewood–Richardson rule are the Littlewood–Richardson coefficients `c^λ_(μν)`. Following the
convention for skew shapes, the inner diagram `μ` is the first argument. These are the functions
in the coproduct formula `Δ s_λ = ∑_μ s_μ ⊗ s_(λ/μ)`.

The skew Schur function vanishes unless `μ ≤ λ`, and it is homogeneous of degree `|λ| - |μ|`. It
is `s_λ` when `μ` is empty and `1` when `μ = λ`, and `ω s_(λ/μ) = s_(λᵗ/μᵗ)`. Skewing commutes
with the coproduct, so applying `s_μ^⊥ ⊗ id` to `Δ s_λ` gives the coproduct of a skew Schur
function, `Δ s_(λ/μ) = ∑_(μ ≤ ν ≤ λ) s_(ν/μ) ⊗ s_(λ/ν)`.

The adjoints of the two Pieri rules read off which Schur functions appear when skewing by `h_r`
and by `e_r`: `h_r^⊥ s_λ` is the sum of the `s_ν` over the diagrams `ν` such that `λ/ν` is a
horizontal strip of `r` cells, and `e_r^⊥ s_λ` is the same sum over vertical strips. Likewise the
adjoint of the Murnaghan–Nakayama rule gives `p_r^⊥ s_λ = ∑ (-1)^(ht(λ/ν)) s_ν` over the `ν` such
that `λ/ν` is a rim hook of `r` cells.

Skewing by `h_1 = p_1` removes one corner of the outer diagram: `h_1^⊥ s_(λ/μ) = ∑_c s_((λ - c)/μ)`.
The largest label of a standard tableau of shape `λ/μ` sits at a corner of `λ` as well, and
deleting it is the corner recursion for standard skew tableaux. Comparing the two recursions,
`⟨s_(λ/μ), h_1ⁿ⟩` with `n = |λ| - |μ|` is the number of standard tableaux of shape `λ/μ`. For
diagrams `μ` and `ν` of the same size, `⟨h_1^⊥ s_μ, h_1^⊥ s_ν⟩` counts the diagrams obtained by
erasing a corner from each of `μ` and `ν`: it is the number of corners of `μ` when `μ = ν`, and
otherwise `1` or `0`, according to whether `μ ⊓ ν` has one cell fewer than `μ`.

The skew Schur function `s_(λ/μ)` is the generating function of the semistandard tableaux of the
skew shape `λ/μ`: its specialization to `d` variables is the skew Schur polynomial
`TauCeti.skewSchurPoly` (`TauCeti.SymmetricFunction.specialization_skewSchur`). The proof reads
coefficients through the Hall inner product. The coefficient of `x^a` in the specialization of `f`
to `d + 1` variables is `⟨h_a, f⟩` for `h_a = ∏ᵢ h_(aᵢ)`
(`TauCeti.SymmetricFunction.hallInner_prod_of_stableHsymm`), and splitting off the last factor of
`h_a` turns it into the coefficient of the remaining exponents in the specialization of
`h_(a_d)^⊥ f` to `d` variables (`TauCeti.SymmetricFunction.coeff_specialization_succ`). For the
skew Schur functions, `h_k^⊥` commutes with `s_μ^⊥` and acts on `s_λ` by the adjoint Pieri rule,
here indexed by diagrams
(`TauCeti.SymmetricFunction.skew_of_stableHsymm_apply_of_stableSchur_shapePartition`). On the
tableau side, erasing the largest letter of a skew tableau gives the same recursion
(`TauCeti.coeff_skewSchurPoly_succ`), so the two agree by induction on the number of variables.

Since the comultiplication is adjoint to the multiplication, the skew Schur functions are the
coefficients of the coproduct of a Schur function in the Schur basis:
`Δ s_λ = ∑_(μ ≤ λ) s_μ ⊗ s_(λ/μ)`.

## Main definitions

* `TauCeti.SymmetricFunction.skewSchur R μ λ`: the skew Schur function `s_(λ/μ) = s_μ^⊥ s_λ`.

## Main results

* `TauCeti.SymmetricFunction.hallInner_skewSchur`: `⟨s_(λ/μ), f⟩ = ⟨s_λ, s_μ f⟩`;
  `Nat.Partition.stableSchurBasis_repr_of_stableSchur_mul_apply`: the Schur coordinate of `s_ν f`
  at `s_λ` is `⟨f, s_(λ/ν)⟩`.
* `TauCeti.SymmetricFunction.skewSchur_eq_sum`,
  `TauCeti.SymmetricFunction.skewSchur_eq_sum_natCard_lrTableau`: for `n + |μ| = |λ|`,
  `s_(λ/μ) = ∑_ν ⟨s_λ, s_μ s_ν⟩ s_ν = ∑_ν c^λ_(μν) s_ν` over the partitions `ν` of `n`.
* `Nat.Partition.hallInner_of_stableSchur_skewSchur`: `⟨s_ν, s_(λ/μ)⟩ = c^λ_(μν)`;
  `TauCeti.SymmetricFunction.hallInner_skewSchur_skewSchur`: for `n = |λ| - |μ|`,
  `⟨s_(λ/μ), s_(λ'/μ')⟩ = ∑_ν c^λ_(μν) c^λ'_(μ'ν)` over the partitions `ν` of `n`.
* `TauCeti.SymmetricFunction.skewSchur_apply_eq_zero`: `s_(λ/μ)` is homogeneous of degree
  `|λ| - |μ|`.
* `TauCeti.SymmetricFunction.of_skewSchur_apply`: `s_(λ/μ)` is its component in degree
  `|λ| - |μ|`.
* `TauCeti.SymmetricFunction.skewSchur_eq_zero_of_not_le`,
  `TauCeti.SymmetricFunction.skewSchur_eq_zero_of_card_lt`: `s_(λ/μ) = 0` unless `μ ≤ λ`, and in
  particular when `|λ| < |μ|`.
* `TauCeti.SymmetricFunction.skew_comp_mulLeft_eq_sum`: the Leibniz rule
  `s_λ^⊥ ∘ s_μ = ∑_τ s_(μ/τ) ∘ s_(λ/τ)^⊥`.
* `TauCeti.SymmetricFunction.skewSchur_bot`, `TauCeti.SymmetricFunction.skewSchur_self`:
  `s_(λ/∅) = s_λ` and `s_(λ/λ) = 1`.
* `TauCeti.SymmetricFunction.omega_skewSchur`: `ω s_(λ/μ) = s_(λᵗ/μᵗ)`.
* `TauCeti.SymmetricFunction.comul_skewSchur`: **the coproduct of a skew Schur function**,
  `Δ s_(λ/μ) = ∑_(μ ≤ ν ≤ λ) s_(ν/μ) ⊗ s_(λ/ν)`.
* `TauCeti.SymmetricFunction.skew_of_stableHsymm_apply_of_stableSchur`,
  `TauCeti.SymmetricFunction.skew_of_stableEsymm_apply_of_stableSchur`: **the adjoint Pieri
  rules**, `h_r^⊥ s_λ = ∑ s_ν` over horizontal strips and `e_r^⊥ s_λ = ∑ s_ν` over vertical
  strips.
* `TauCeti.SymmetricFunction.skew_of_stablePsum_apply_of_stableSchur`: **the adjoint
  Murnaghan–Nakayama rule** `p_r^⊥ s_λ = ∑ (-1)^(ht(λ/ν)) s_ν` over rim hooks.
* `TauCeti.SymmetricFunction.skew_of_stableHsymm_one_apply_of_stableSchur`:
  `h_1^⊥ s_λ = ∑_c s_(λ - c)` over the corners `c` of `λ`.
* `TauCeti.SymmetricFunction.skew_of_stableHsymm_one_apply_skewSchur`:
  `h_1^⊥ s_(λ/μ) = ∑_c s_((λ - c)/μ)` over the corners `c` of `λ`.
* `YoungDiagram.hallInner_skew_of_stableHsymm_one_self`,
  `TauCeti.SymmetricFunction.hallInner_skew_of_stableHsymm_one_of_ne`: the pairings
  `⟨h_1^⊥ s_μ, h_1^⊥ s_ν⟩` for diagrams `μ` and `ν` of the same size.
* `TauCeti.SymmetricFunction.hallInner_skewSchur_of_stableHsymm_one_pow`: `⟨s_(λ/μ), h_1ⁿ⟩` is the
  number of standard tableaux of shape `λ/μ`.
* `TauCeti.SymmetricFunction.skew_of_stableHsymm_apply_of_stableSchur_shapePartition`: the adjoint
  Pieri rule `h_k^⊥ s_λ = ∑ s_ν` over the diagrams `ν` with `λ/ν` a horizontal strip of `k` cells.
* `TauCeti.SymmetricFunction.skew_of_stableHsymm_apply_skewSchur`: the adjoint Pieri rule
  `h_k^⊥ s_(λ/μ) = ∑ s_(ν/μ)` over the diagrams `ν` with `λ/ν` a horizontal strip of `k` cells.
* `TauCeti.SymmetricFunction.specialization_skewSchur`: the specialization of `s_(λ/μ)` to `d`
  variables is the skew Schur polynomial.
* `TauCeti.SymmetricFunction.comul_of_stableSchur_shapePartition`: **the coproduct formula**
  `Δ s_λ = ∑_(μ ≤ λ) s_μ ⊗ s_(λ/μ)`.
* `TauCeti.SymmetricFunction.comul_of_stableSchur`: the coproduct formula with
  Littlewood–Richardson coefficients, `Δ s_λ = ∑_(μ, ν) c^λ_(μν) s_μ ⊗ s_ν`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5: skew Schur functions, defined by `⟨s_(λ/μ), s_ν⟩ = ⟨s_λ, s_μ s_ν⟩`, their vanishing
  unless `μ ⊂ λ` and `ω s_(λ/μ) = s_(λ'/μ')`; Example 3: `s_(λ/μ) = s_μ^⊥ s_λ`; the tableau
  expansion of `s_(λ/μ)`, and Example 25 on the coproduct.
* D. Grinberg, V. Reiner, *Hopf algebras in combinatorics*, Section 2.8: skewing operators, the
  skew Schur functions as `s_μ^⊥ s_λ` and the adjoint Pieri rules; Proposition 2.3.6(v) (arXiv
  version 7): the coproduct `Δ s_(λ/μ) = ∑_(μ ≤ ν ≤ λ) s_(ν/μ) ⊗ s_(λ/ν)`.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Section 7.15 and Theorem A1.3.3: the
  Littlewood–Richardson coefficients of skew Schur functions.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0.
  `TauCeti.SymmetricFunction.hallInner_skewSchur_skewSchur` corresponds to
  `EnumerativeCombinatorics.hallInner_skewSchurFun_eq_sum_of_le` in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/InverseReadingWords.lean`.
-/

public section

open DirectSum MvPolynomial TensorProduct YoungDiagram

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R]

variable (R) in
/-- **The skew Schur function** `s_(λ/μ) = s_μ^⊥ s_λ` of the inner diagram `μ` and the outer
diagram `λ`, in that argument order: the image of the Schur function `s_λ` under the skewing
operator of `s_μ`, where `s_λ` is the Schur function of the shape partition of `λ` in degree
`|λ|`. The diagrams may be of any sizes; `s_(λ/μ)` vanishes unless `μ ≤ λ`
(`TauCeti.SymmetricFunction.skewSchur_eq_zero_of_not_le`). -/
noncomputable def skewSchur (inner outer : YoungDiagram) : SymmetricFunction R :=
  skew R (of _ inner.card (stableSchur R (shapePartition inner)))
    (of _ outer.card (stableSchur R (shapePartition outer)))

/-- The skew Schur function `s_(λ/μ)` is `s_μ^⊥ s_λ`. -/
theorem skewSchur_def (inner outer : YoungDiagram) :
    skewSchur R inner outer =
      skew R (of _ inner.card (stableSchur R (shapePartition inner)))
        (of _ outer.card (stableSchur R (shapePartition outer))) :=
  (rfl)

/-- The skew Schur function of the diagrams of two partitions is the skewing operator of the
Schur function of the inner partition applied to that of the outer partition. -/
theorem skewSchur_ofPartition {m n : ℕ} (ν : m.Partition) (μ : n.Partition) :
    skewSchur R (ofPartition ν) (ofPartition μ) =
      skew R (of _ m (stableSchur R ν)) (of _ n (stableSchur R μ)) := by
  rw [skewSchur_def, of_stableSchur_shapePartition_ofPartition,
    of_stableSchur_shapePartition_ofPartition]

/-- **The skew Schur function is adjoint to multiplication**: `⟨s_(λ/μ), f⟩ = ⟨s_λ, s_μ f⟩`. -/
@[simp]
theorem hallInner_skewSchur (inner outer : YoungDiagram) (f : SymmetricFunction R) :
    hallInner R (skewSchur R inner outer) f =
      hallInner R (of _ outer.card (stableSchur R (shapePartition outer)))
        (of _ inner.card (stableSchur R (shapePartition inner)) * f) :=
  hallInner_skew _ _ _

/-- **The Schur coordinates of a product `s_ν f` are Hall pairings with skew Schur functions**: the
coordinate of `s_ν f` at `s_λ` is `⟨f, s_(λ/ν)⟩`, for every symmetric function `f` and partitions
`ν` and `λ` of any sizes. -/
theorem _root_.Nat.Partition.stableSchurBasis_repr_of_stableSchur_mul_apply {m k : ℕ}
    (ν : m.Partition) (f : SymmetricFunction R) (lam : k.Partition) :
    (stableSchurBasis R k).repr ((of _ m (stableSchur R ν) * f : SymmetricFunction R) k) lam =
      hallInner R f (skewSchur R (ofPartition ν) (ofPartition lam)) := by
  rw [← hallInner_of_stableSchur_left, ← hallInner_skew, ← skewSchur_ofPartition, hallInner_comm]

/-- **The Schur expansion of a skew Schur function**: if `n + |μ| = |λ|`, then
`s_(λ/μ) = ∑_ν ⟨s_λ, s_μ s_ν⟩ s_ν`, the sum running over the partitions `ν` of `n`. -/
theorem skewSchur_eq_sum {inner outer : YoungDiagram} {n : ℕ} (h : n + inner.card = outer.card) :
    skewSchur R inner outer =
      ∑ ν : n.Partition,
        hallInner R (of _ outer.card (stableSchur R (shapePartition outer)))
            (of _ inner.card (stableSchur R (shapePartition inner)) *
              of _ n (stableSchur R ν)) •
          of _ n (stableSchur R ν) :=
  skew_of_apply_of_eq_sum _ _ h

/-- **The skew Schur function `s_(λ/μ)` is homogeneous of degree `|λ| - |μ|`**: its component in
degree `k` vanishes unless `k + |μ| = |λ|`. In particular `s_(λ/μ) = 0` when `|λ| < |μ|`. -/
theorem skewSchur_apply_eq_zero {inner outer : YoungDiagram} {k : ℕ}
    (h : k + inner.card ≠ outer.card) : skewSchur R inner outer k = 0 :=
  skew_of_of_apply_eq_zero _ _ h

/-- **Pairing a Schur function with a skew Schur function gives a Littlewood–Richardson
coefficient**: `⟨s_ν, s_(λ/μ)⟩ = c^λ_(μν)`. This holds for diagrams `μ` and `λ` of any sizes: both
sides vanish unless `|λ| = |μ| + |ν|`. -/
theorem _root_.Nat.Partition.hallInner_of_stableSchur_skewSchur {n : ℕ} (ν : n.Partition)
    (inner outer : YoungDiagram) :
    hallInner R (of _ n (stableSchur R ν)) (skewSchur R inner outer) =
      Nat.card (LRTableau inner outer (ofPartition ν)) := by
  simpa only [schurBasis_repr_apply, Nat.Partition.stableSchurBasis_repr_of_stableSchur_mul_apply,
    ofPartition_shapePartition, of_stableSchur_shapePartition_ofPartition] using
    schurBasis_repr_of_stableSchur_mul_of_stableSchur (R := R) inner (ofPartition ν) outer

/-- **The Littlewood–Richardson expansion of a skew Schur function**: if `n + |μ| = |λ|`, then
`s_(λ/μ) = ∑_ν c^λ_(μν) s_ν`, the sum running over the partitions `ν` of `n`, with the
Littlewood–Richardson coefficient `c^λ_(μν) = Nat.card (LRTableau μ λ ν)`. -/
theorem skewSchur_eq_sum_natCard_lrTableau {inner outer : YoungDiagram} {n : ℕ}
    (h : n + inner.card = outer.card) :
    skewSchur R inner outer =
      ∑ ν : n.Partition, Nat.card (LRTableau inner outer (ofPartition ν)) •
        of _ n (stableSchur R ν) := by
  rw [skewSchur_eq_sum h]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← hallInner_skewSchur, hallInner_comm, ν.hallInner_of_stableSchur_skewSchur,
    Nat.cast_smul_eq_nsmul]

/-- **A skew Schur function vanishes unless the inner diagram is contained in the outer one**:
`s_(λ/μ) = 0` when `μ ≰ λ`, even when `|μ| ≤ |λ|`. -/
theorem skewSchur_eq_zero_of_not_le {inner outer : YoungDiagram} (h : ¬inner ≤ outer) :
    skewSchur R inner outer = 0 := by
  by_cases hc : inner.card ≤ outer.card
  · rw [skewSchur_eq_sum_natCard_lrTableau (Nat.sub_add_cancel hc)]
    refine Finset.sum_eq_zero fun ν _ => ?_
    -- A Littlewood–Richardson tableau of shape `λ/μ` exists only when `μ ≤ λ`.
    have : IsEmpty (LRTableau inner outer (ofPartition ν)) := ⟨fun T => h T.val.le⟩
    rw [Nat.card_of_isEmpty, zero_smul]
  · exact DirectSum.ext fun k => by rw [skewSchur_apply_eq_zero (by omega), DirectSum.zero_apply]

/-- **A skew Schur function vanishes when the inner diagram is larger**: `s_(λ/μ) = 0` when
`|λ| < |μ|`. -/
@[simp]
theorem skewSchur_eq_zero_of_card_lt {inner outer : YoungDiagram} (h : outer.card < inner.card) :
    skewSchur R inner outer = 0 :=
  skew_of_of_eq_zero_of_lt _ _ h

/-- **The Hall inner product of two skew Schur functions**: if `n = |λ| - |μ|`, then
`⟨s_(λ/μ), s_(λ'/μ')⟩ = ∑_ν c^λ_(μν) c^λ'_(μ'ν)`, the sum running over the partitions `ν` of `n`.
The subtraction is truncated, so `n = 0` when `|λ| < |μ|`; then both sides vanish. The diagrams `μ'`
and `λ'` may have any sizes: both sides vanish unless `n + |μ'| = |λ'|`. -/
theorem hallInner_skewSchur_skewSchur {inner outer : YoungDiagram} {n : ℕ}
    (h : outer.card - inner.card = n) (inner' outer' : YoungDiagram) :
    hallInner R (skewSchur R inner outer) (skewSchur R inner' outer') =
      ∑ ν : n.Partition, (Nat.card (LRTableau inner outer (ofPartition ν)) : R) *
        Nat.card (LRTableau inner' outer' (ofPartition ν)) := by
  by_cases hc : inner.card ≤ outer.card
  · rw [skewSchur_eq_sum_natCard_lrTableau (by omega : n + inner.card = outer.card), map_sum,
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_nsmul, LinearMap.smul_apply, ν.hallInner_of_stableSchur_skewSchur, nsmul_eq_mul]
  · -- The skew Schur function `s_(λ/μ)` and its Littlewood–Richardson coefficients vanish.
    simp [← Nat.Partition.hallInner_of_stableSchur_skewSchur,
      skewSchur_eq_zero_of_card_lt (not_le.mp hc)]

/-- **A skew Schur function is its homogeneous component of degree `|λ| - |μ|`**: if
`n + |μ| = |λ|`, then the component of `s_(λ/μ)` in degree `n`, placed back in `Λ_R`, is
`s_(λ/μ)`. -/
@[simp]
theorem of_skewSchur_apply {inner outer : YoungDiagram} {n : ℕ} (h : n + inner.card = outer.card) :
    of _ n (skewSchur R inner outer n) = skewSchur R inner outer := by
  obtain rfl : n = outer.card - inner.card := by omega
  exact of_skew_of_of_apply _ _

/-- **The Leibniz rule for skewing a product by a Schur function, in skew Schur functions**:
`s_λ^⊥ ∘ s_μ = ∑_τ s_(μ/τ) ∘ s_(λ/τ)^⊥`, the sum running over the partitions `τ` of the `j ≤ |λ|`,
where `s_μ` and `s_(μ/τ)` stand for multiplication by them. It comes from the coproduct
`Δ s_λ = ∑_τ s_τ ⊗ s_τ^⊥ s_λ`. -/
theorem skew_comp_mulLeft_eq_sum {inner₁ inner₂ : YoungDiagram} :
    skew R (of _ inner₁.card (stableSchur R (shapePartition inner₁))) ∘ₗ
        LinearMap.mulLeft R (of _ inner₂.card (stableSchur R (shapePartition inner₂)) :
          SymmetricFunction R) =
      ∑ j ∈ Finset.range (inner₁.card + 1), ∑ τ : j.Partition,
        LinearMap.mulLeft R (skewSchur R (ofPartition τ) inner₂) ∘ₗ
          skew R (skewSchur R (ofPartition τ) inner₁) := by
  have hskew (j : ℕ) (τ : j.Partition) (x : YoungDiagram) :
      skew R (of _ j (stableSchur R τ)) (of _ x.card (stableSchur R (shapePartition x))) =
        skewSchur R (ofPartition τ) x := by
    rw [skewSchur_def, of_stableSchur_shapePartition_ofPartition]
  -- The coproduct `Δ s_λ`, as a sum over the partitions `τ` with `|τ| ≤ |λ|`
  rw [skew_comp_mulLeft
    { index := (Finset.range (inner₁.card + 1)).sigma fun _ => Finset.univ
      left := fun τ => of _ τ.1 (stableSchur R τ.2)
      right := fun τ => skew R (of _ τ.1 (stableSchur R τ.2))
        (of _ inner₁.card (stableSchur R (shapePartition inner₁)))
      eq := by rw [comul_of_eq_sum_stableSchur_tmul_skew, Finset.sum_sigma] }, Finset.sum_sigma]
  simp only [hskew]

/-- **Skewing by the empty diagram**: `s_(λ/∅) = s_λ`. -/
@[simp]
theorem skewSchur_bot (outer : YoungDiagram) :
    skewSchur R ⊥ outer = of _ outer.card (stableSchur R (shapePartition outer)) := by
  rw [skewSchur_def, of_stableSchur_shapePartition_bot, map_one, one_apply_eq_self]

/-- **A diagram skewed by itself**: `s_(λ/λ) = 1`. -/
@[simp]
theorem skewSchur_self (outer : YoungDiagram) : skewSchur R outer outer = 1 := by
  rw [skewSchur_eq_sum (zero_add _), Fintype.sum_unique, stableSchur_eq_stableSymmetricOne]
  simp

/-- **`ω s_(λ/μ) = s_(λᵗ/μᵗ)`**: the involution `ω` sends a skew Schur function to the skew Schur
function of the transposed diagrams. -/
@[simp]
theorem omega_skewSchur (inner outer : YoungDiagram) :
    omega R (skewSchur R inner outer) = skewSchur R inner.transpose outer.transpose := by
  rw [skewSchur_def, omega_skew_apply, omega_of_stableSchur_shapePartition,
    omega_of_stableSchur_shapePartition, skewSchur_def]

/-- **The coproduct of a skew Schur function**: `Δ s_(λ/μ) = ∑_(μ ≤ ν ≤ λ) s_(ν/μ) ⊗ s_(λ/ν)`.
It is the image of `Δ s_λ = ∑_(ν ≤ λ) s_ν ⊗ s_(λ/ν)` under `s_μ^⊥ ⊗ id`, since skewing commutes
with the coproduct (`TauCeti.SymmetricFunction.comul_skew_apply_eq_rTensor`); the terms with
`μ ≰ ν` vanish. -/
@[simp]
theorem comul_skewSchur (inner outer : YoungDiagram) :
    Coalgebra.comul (R := R) (skewSchur R inner outer) =
      ∑ ν ∈ Finset.Icc inner outer, skewSchur R inner ν ⊗ₜ[R] skewSchur R ν outer := by
  classical
  -- Index the expansion of `Δ s_λ` in the Schur basis by the diagrams `ν ≤ λ`.
  let S : Finset (Σ n : ℕ, n.Partition) :=
    (Finset.Iic outer).image fun ν => ⟨ν.card, shapePartition ν⟩
  have hS : ∀ τ ∉ S, skew R (schurBasis R τ)
      (of _ outer.card (stableSchur R (shapePartition outer))) = 0 := by
    rintro ⟨n, τ⟩ hτ
    obtain ⟨ν, rfl, rfl⟩ : ∃ (ν : YoungDiagram) (h : ν.card = n), ν.toPartition h = τ :=
      ⟨_, _, toPartition_ofPartition⟩
    rw [toPartition_eq_shapePartition] at hτ ⊢
    rw [schurBasis_apply, ← skewSchur_def]
    exact skewSchur_eq_zero_of_not_le fun hle =>
      hτ (Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr hle))
  rw [skewSchur_def, comul_skew_apply_eq_rTensor, comul_eq_sum_tmul_skew hallInner_schurBasis _ hS,
    Finset.sum_image fun ν _ ν' _ h => by
      simpa only [ofPartition_shapePartition] using
        congrArg (fun α : Σ n : ℕ, n.Partition => ofPartition α.2) h, map_sum]
  simp only [LinearMap.rTensor_tmul, schurBasis_apply, ← skewSchur_def]
  -- Only the diagrams `ν ≥ μ` contribute, since `s_(ν/μ) = 0` otherwise.
  refine (Finset.sum_subset (fun ν hν => Finset.mem_Iic.mpr (Finset.mem_Icc.mp hν).2)
    fun ν hνo hν => ?_).symm
  rw [skewSchur_eq_zero_of_not_le fun hle => hν (Finset.mem_Icc.mpr ⟨hle, Finset.mem_Iic.mp hνo⟩),
    TensorProduct.zero_tmul]

open scoped Classical in
/-- **The adjoint Pieri rule**: for a partition `μ` of `n + r`, `h_r^⊥ s_μ = ∑_ν s_ν`, the sum
running over the partitions `ν` of `n` whose diagram is contained in that of `μ` with a horizontal
strip as complement. -/
theorem skew_of_stableHsymm_apply_of_stableSchur {n r : ℕ} (μ : (n + r).Partition) :
    skew R (of _ r (stableHsymm R r)) (of _ (n + r) (stableSchur R μ)) =
      ∑ ν : n.Partition with (ofPartition μ).InterlacedBy (ofPartition ν),
        of _ n (stableSchur R ν) := by
  simp_rw [skew_of_apply_of_eq_sum _ _ rfl, of_stableHsymm_mul_of_stableSchur,
    hallInner_of_stableSchur_sum, Finset.mem_filter, Finset.mem_univ, true_and, ite_smul,
    one_smul, zero_smul, Finset.sum_filter]

open scoped Classical in
/-- **The adjoint dual Pieri rule**: for a partition `μ` of `n + r`, `e_r^⊥ s_μ = ∑_ν s_ν`, the
sum running over the partitions `ν` of `n` whose diagram is contained in that of `μ` with a
vertical strip as complement. -/
theorem skew_of_stableEsymm_apply_of_stableSchur {n r : ℕ} (μ : (n + r).Partition) :
    skew R (of _ r (stableEsymm R r)) (of _ (n + r) (stableSchur R μ)) =
      ∑ ν : n.Partition with (ofPartition μ).IsVerticalStrip (ofPartition ν),
        of _ n (stableSchur R ν) := by
  simp_rw [skew_of_apply_of_eq_sum _ _ rfl, of_stableEsymm_mul_of_stableSchur,
    hallInner_of_stableSchur_sum, Finset.mem_filter, Finset.mem_univ, true_and, ite_smul,
    one_smul, zero_smul, Finset.sum_filter]

open scoped Classical in
/-- **The adjoint Murnaghan–Nakayama rule**: for a partition `μ` of `n + r` with `r ≠ 0`,
`p_r^⊥ s_μ = ∑_ν (-1)^(ht(μ/ν)) s_ν`, the sum running over the partitions `ν` of `n` whose diagram
is contained in that of `μ` with a rim hook as complement. -/
theorem skew_of_stablePsum_apply_of_stableSchur {n r : ℕ} (hr : r ≠ 0) (μ : (n + r).Partition) :
    skew R (of _ r (stablePsum R hr)) (of _ (n + r) (stableSchur R μ)) =
      ∑ ν : n.Partition with (ofPartition μ).IsRimHook (ofPartition ν),
        (-1 : R) ^ (ofPartition μ).rimHookHeight (ofPartition ν) • of _ n (stableSchur R ν) := by
  simp_rw [skew_of_apply_of_eq_sum _ _ rfl, of_stablePsum_mul_of_stableSchur,
    hallInner_of_stableSchur_sum_smul, Finset.mem_filter, Finset.mem_univ, true_and, ite_smul,
    zero_smul, Finset.sum_filter]

/-- **Skewing a Schur function by `h_1` removes a corner**: `h_1^⊥ s_λ = ∑_c s_(λ - c)`, the sum
running over the corners `c` of `λ`, where `λ - c` is `λ` with the cell `c` erased. -/
theorem skew_of_stableHsymm_one_apply_of_stableSchur (outer : YoungDiagram) :
    skew R (of _ 1 (stableHsymm R 1)) (of _ outer.card (stableSchur R (shapePartition outer))) =
      ∑ c ∈ outer.corners,
        of _ (outer.erase c).card (stableSchur R (shapePartition (outer.erase c))) := by
  by_cases h0 : outer.card = 0
  · -- An empty diagram has no corners, and `h_1^⊥` kills the symmetric functions of degree `0`.
    have hc : outer.corners = ∅ := Finset.eq_empty_of_forall_notMem fun c hc => by
      have := (mem_corners.mp hc).card_pos
      omega
    rw [hc, Finset.sum_empty]
    exact DirectSum.ext fun k => by
      rw [skew_of_of_apply_eq_zero _ _ (by omega), DirectSum.zero_apply]
  obtain ⟨n, hn⟩ : ∃ n, outer.card = n + 1 := Nat.exists_eq_add_one.mpr (by omega)
  -- Since `h_1 = p_1`, this is the adjoint Murnaghan–Nakayama rule for rim hooks of one cell,
  -- which are the corners, of height `0`.
  rw [← of_stableSchur_toPartition outer hn, ← stablePsum_one,
    skew_of_stablePsum_apply_of_stableSchur, ofPartition_toPartition]
  refine (Finset.sum_congr rfl fun ν _ => ?_).trans
    ((sum_isRimHook_ofPartition_eq_sum_corners hn fun D => (-1 : R) ^ outer.rimHookHeight D •
      of _ D.card (stableSchur R (shapePartition D))).trans
      (Finset.sum_congr rfl fun c hc => ?_))
  · rw [of_stableSchur_shapePartition_ofPartition]
  · rw [(mem_corners.mp hc).rimHookHeight_erase, pow_zero, one_smul]

/-- **Skewing by `h_1` removes a corner**: `h_1^⊥ s_(λ/μ) = ∑_c s_((λ - c)/μ)`, the sum running
over the corners `c` of the outer diagram `λ`, where `λ - c` is `λ` with the cell `c` erased. For
`μ = ∅` it is `TauCeti.SymmetricFunction.skew_of_stableHsymm_one_apply_of_stableSchur`. -/
theorem skew_of_stableHsymm_one_apply_skewSchur (inner outer : YoungDiagram) :
    skew R (of _ 1 (stableHsymm R 1)) (skewSchur R inner outer) =
      ∑ c ∈ outer.corners, skewSchur R inner (outer.erase c) := by
  have hcomm := LinearMap.congr_fun ((commute_skew (of _ 1 (stableHsymm R 1))
    (of _ inner.card (stableSchur R (shapePartition inner)))).eq)
    (of _ outer.card (stableSchur R (shapePartition outer)))
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply] at hcomm
  simp only [skewSchur_def]
  rw [hcomm, skew_of_stableHsymm_one_apply_of_stableSchur, map_sum]

open scoped Classical in
/-- The pairing of `h_1^⊥ s_μ` and `h_1^⊥ s_ν` counts the pairs of corners of `μ` and `ν` whose
erasures leave the same diagram. -/
private theorem hallInner_skew_stableHsymm_one_eq_sum (μ ν : YoungDiagram) :
    hallInner R
        (skew R (of _ 1 (stableHsymm R 1)) (of _ μ.card (stableSchur R (shapePartition μ))))
        (skew R (of _ 1 (stableHsymm R 1)) (of _ ν.card (stableSchur R (shapePartition ν)))) =
      ∑ c ∈ μ.corners, ∑ d ∈ ν.corners, if μ.erase c = ν.erase d then 1 else 0 := by
  simp only [skew_of_stableHsymm_one_apply_of_stableSchur, map_sum, LinearMap.sum_apply,
    hallInner_of_stableSchur_shapePartition]
  exact Finset.sum_comm

/-- **The square length of `h_1^⊥ s_μ` is the number of corners of `μ`**, as `h_1^⊥ s_μ` is the sum
of the distinct Schur functions `s_(μ - c)` over the corners `c` of `μ`. -/
theorem _root_.YoungDiagram.hallInner_skew_of_stableHsymm_one_self (μ : YoungDiagram) :
    hallInner R
        (skew R (of _ 1 (stableHsymm R 1)) (of _ μ.card (stableSchur R (shapePartition μ))))
        (skew R (of _ 1 (stableHsymm R 1)) (of _ μ.card (stableSchur R (shapePartition μ)))) =
      μ.corners.card := by
  rw [hallInner_skew_stableHsymm_one_eq_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  simp [erase_inj (mem_corners.mp hc).mem, hc]

/-- **The pairing of `h_1^⊥ s_μ` and `h_1^⊥ s_ν`** for distinct diagrams `μ` and `ν` with the same
number of cells: it is `1` if `μ ⊓ ν` has one cell fewer than `μ`, and `0` otherwise, as a diagram
obtained both from `μ` and from `ν` by erasing a corner is `μ ⊓ ν`. -/
theorem hallInner_skew_of_stableHsymm_one_of_ne {μ ν : YoungDiagram} (hne : μ ≠ ν)
    (hcard : μ.card = ν.card) :
    hallInner R
        (skew R (of _ 1 (stableHsymm R 1)) (of _ μ.card (stableSchur R (shapePartition μ))))
        (skew R (of _ 1 (stableHsymm R 1)) (of _ ν.card (stableSchur R (shapePartition ν)))) =
      if (μ ⊓ ν).card + 1 = μ.card then 1 else 0 := by
  classical
  -- A diagram obtained by erasing a corner from each of `μ` and `ν` is covered by both.
  have hinf {c d : ℕ × ℕ} (hc : c ∈ μ.corners) (hd : d ∈ ν.corners)
      (h : μ.erase c = ν.erase d) : μ.erase c = μ ⊓ ν := by
    have hcμ := (mem_corners.mp hc).erase_covBy
    have hcν : μ.erase c ⋖ ν := h ▸ (mem_corners.mp hd).erase_covBy
    exact (hcμ.wcovBy.inf_eq hcν.wcovBy hne).symm
  rw [hallInner_skew_stableHsymm_one_eq_sum]
  split_ifs with h
  · obtain ⟨c, hc, hce⟩ := exists_isCorner_erase_eq_of_le inf_le_left h
    obtain ⟨d, hd, hde⟩ := exists_isCorner_erase_eq_of_le inf_le_right (h.trans hcard)
    rw [Finset.sum_eq_single_of_mem c (mem_corners.mpr hc) fun c' hc' hcc =>
        Finset.sum_eq_zero fun d' hd' => ite_eq_right fun he => hcc
          ((erase_inj hc.mem).mp (hce.trans (hinf hc' hd' he).symm)).symm,
      Finset.sum_eq_single_of_mem d (mem_corners.mpr hd) fun d' _ hd' =>
        ite_eq_right fun he => hd' ((erase_inj hd.mem).mp (hde.trans (hce.symm.trans he))).symm,
      ite_eq_left (hce.trans hde.symm)]
  · refine Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun d hd =>
      ite_eq_right fun he => h ?_
    rw [← hinf hc hd he, (mem_corners.mp hc).card_erase]

/-- **`⟨s_(λ/μ), h_1ⁿ⟩` counts the standard skew tableaux**: for `n = |λ| - |μ|` the pairing of the
skew Schur function `s_(λ/μ)` with `h_1ⁿ` is the number of standard tableaux of shape `λ/μ`, both
sides vanishing unless `μ ≤ λ`. -/
theorem hallInner_skewSchur_of_stableHsymm_one_pow (inner outer : YoungDiagram) :
    hallInner R (skewSchur R inner outer) (of _ 1 (stableHsymm R 1) ^ (outer.card - inner.card)) =
      Fintype.card (SkewStandardYoungTableau inner outer) := by
  induction hn : outer.card - inner.card generalizing outer with
  | zero =>
    by_cases hle : inner ≤ outer
    · obtain rfl : inner = outer := YoungDiagram.ext (Finset.eq_of_subset_of_card_le
        (YoungDiagram.cells_subset_iff.mpr hle) (by simp only [YoungDiagram.card] at hn; omega))
      rw [skewSchur_self, pow_zero, hallInner_one_left, Bialgebra.counit_one, Fintype.card_unique,
        Nat.cast_one]
    · have : IsEmpty (SkewStandardYoungTableau inner outer) := ⟨fun T => hle T.le⟩
      rw [skewSchur_eq_zero_of_not_le hle, map_zero, LinearMap.zero_apply, Fintype.card_eq_zero,
        Nat.cast_zero]
  | succ n ih =>
    have hlt : inner.card < outer.card := by omega
    rw [pow_succ', ← hallInner_skew, skew_of_stableHsymm_one_apply_skewSchur, map_sum,
      LinearMap.sum_apply, SkewStandardYoungTableau.card_eq_sum_corners hlt,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun c hc => ih (outer.erase c) ?_
    have := (YoungDiagram.mem_corners.mp hc).card_erase
    omega

/-! ### Specialization to finitely many variables -/

/-- **The adjoint Pieri rule**: `h_k^⊥ s_λ = ∑ s_ν`, the sum over the diagrams `ν` of size
`|λ| - k` such that `λ/ν` is a horizontal strip. These are exactly the `ν` for which `s_λ` occurs
in `h_k s_ν` by the Pieri rule. -/
theorem skew_of_stableHsymm_apply_of_stableSchur_shapePartition (k : ℕ) (outer : YoungDiagram) :
    skew R (of _ k (stableHsymm R k)) (of _ outer.card (stableSchur R (shapePartition outer))) =
      ∑ ν ∈ YoungDiagram.interlacingShapes (outer.colLen 0) outer with ν.card + k = outer.card,
        of _ ν.card (stableSchur R (shapePartition ν)) := by
  classical
  refine ext_hallInner_of_stableSchur_shapePartition fun ν => ?_
  -- Both sides pair with `s_ν` to `1` exactly when `λ/ν` is a horizontal strip of `k` cells.
  have hpair {m : ℕ} (ρ : m.Partition) :
      hallInner R (of _ outer.card (stableSchur R (shapePartition outer)))
        (of _ m (stableSchur R ρ)) = if outer = YoungDiagram.ofPartition ρ then 1 else 0 := by
    rw [← of_stableSchur_shapePartition_ofPartition ρ, hallInner_of_stableSchur_shapePartition]
  rw [hallInner_skew, of_stableHsymm_mul_of_stableSchur, map_sum, map_sum, LinearMap.sum_apply]
  simp only [hpair, hallInner_of_stableSchur_shapePartition, ofPartition_shapePartition,
    Finset.sum_ite_eq', Finset.mem_filter, YoungDiagram.mem_interlacingShapes]
  by_cases hcard : ν.card + k = outer.card
  · have hρ (ρ : (ν.card + k).Partition) :
        outer = YoungDiagram.ofPartition ρ ↔ outer.toPartition hcard.symm = ρ := by
      rw [← YoungDiagram.ofPartition_injective.eq_iff, YoungDiagram.ofPartition_toPartition,
        eq_comm]
    simp only [hρ, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      YoungDiagram.ofPartition_toPartition, hcard, and_true]
    exact if_congr ⟨fun h => ⟨h, YoungDiagram.colLen_le_of_le h.le 0⟩, fun h => h.1⟩ rfl rfl
  · have hρ (ρ : (ν.card + k).Partition) : outer ≠ YoungDiagram.ofPartition ρ := fun h =>
      hcard (by rw [h, YoungDiagram.card_ofPartition])
    simp [hρ, hcard]

/-- **The adjoint Pieri rule for skew Schur functions**: `h_k^⊥ s_(λ/μ) = ∑ s_(ν/μ)`, the sum over
the diagrams `ν` of size `|λ| - k` such that `λ/ν` is a horizontal strip. Skewing by `h_k`
commutes with skewing by `s_μ`, and acts on `s_λ` by
`TauCeti.SymmetricFunction.skew_of_stableHsymm_apply_of_stableSchur_shapePartition`. -/
theorem skew_of_stableHsymm_apply_skewSchur (k : ℕ) (inner outer : YoungDiagram) :
    skew R (of _ k (stableHsymm R k)) (skewSchur R inner outer) =
      ∑ ν ∈ YoungDiagram.interlacingShapes (outer.colLen 0) outer with ν.card + k = outer.card,
        skewSchur R inner ν := by
  simp only [skewSchur_def]
  rw [← mul_apply_eq_comp, ← (commute_skew _ _).eq, mul_apply_eq_comp,
    skew_of_stableHsymm_apply_of_stableSchur_shapePartition, map_sum]

/-- **The skew Schur function is the generating function of skew tableaux**: its specialization to
`d` variables is the skew Schur polynomial, the sum of the weight monomials of the semistandard
tableaux of shape `λ/μ` with entries below `d`. -/
@[simp]
theorem specialization_skewSchur (d : ℕ) (inner outer : YoungDiagram) :
    specialization R d (skewSchur R inner outer) = skewSchurPoly d R inner outer := by
  classical
  induction d generalizing outer with
  | zero =>
    ext a
    rw [← hallInner_prod_of_stableHsymm, Finset.univ_eq_empty, Finset.prod_empty, hallInner_comm,
      hallInner_skewSchur, mul_one, hallInner_of_stableSchur_shapePartition, skewSchurPoly_zero,
      Subsingleton.elim a 0]
    simp only [eq_comm (a := outer)]
    split_ifs <;> simp
  | succ d ih =>
    ext a
    -- Skewing by `h_(a d)` follows the adjoint Pieri rule; the skew tableaux satisfy the same
    -- recursion.
    rw [coeff_specialization_succ, skew_of_stableHsymm_apply_skewSchur, map_sum, coeff_sum,
      coeff_skewSchurPoly_succ]
    exact Finset.sum_congr rfl fun ν _ => by rw [ih]

/-! ### The coproduct of a Schur function -/

/-- **The coproduct formula for Schur functions**: `Δ s_λ = ∑_(μ ≤ λ) s_μ ⊗ s_(λ/μ)`, the sum
over the diagrams `μ` contained in `λ`. -/
theorem comul_of_stableSchur_shapePartition (outer : YoungDiagram) :
    Coalgebra.comul (R := R) (of _ outer.card (stableSchur R (shapePartition outer)) :
        SymmetricFunction R) =
      ∑ μ ∈ (YoungDiagram.finite_Iic outer).toFinset,
        of _ μ.card (stableSchur R (shapePartition μ)) ⊗ₜ[R] skewSchur R μ outer := by
  classical
  -- Index the terms of the expansion of `Δ s_λ` in the Schur basis by the diagrams `μ ≤ λ`.
  rw [comul_eq_sum_tmul_skew hallInner_schurBasis _
    (S := (YoungDiagram.finite_Iic outer).toFinset.image fun μ => ⟨μ.card, shapePartition μ⟩) ?_,
    Finset.sum_image fun μ _ ν _ h => ?_]
  · simp only [schurBasis_apply, skewSchur_def]
  · simpa only [ofPartition_shapePartition] using
      congrArg (fun α : Σ n : ℕ, n.Partition => YoungDiagram.ofPartition α.2) h
  · rintro ⟨n, ν⟩ hν
    obtain ⟨μ, rfl, rfl⟩ : ∃ (μ : YoungDiagram) (h : μ.card = n), μ.toPartition h = ν :=
      ⟨_, _, YoungDiagram.toPartition_ofPartition⟩
    rw [toPartition_eq_shapePartition] at hν ⊢
    rw [schurBasis_apply, ← skewSchur_def]
    exact skewSchur_eq_zero_of_not_le fun hle =>
      hν (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hle))

variable (R) in
/-- **The coproduct formula for Schur functions, with Littlewood–Richardson coefficients**: for a
partition `λ` of `n`, `Δ s_λ = ∑_(μ, ν) c^λ_(μν) s_μ ⊗ s_ν`, the sum running over the pairs of
partitions `μ` of `i` and `ν` of `j` with `i + j = n`, with the Littlewood–Richardson coefficient
`c^λ_(μν) = Nat.card (LRTableau μ λ ν)`. -/
theorem comul_of_stableSchur {n : ℕ} (κ : n.Partition) :
    Coalgebra.comul (R := R) (of _ n (stableSchur R κ) : SymmetricFunction R) =
      ∑ p ∈ Finset.antidiagonal n, ∑ μ : p.1.Partition, ∑ ν : p.2.Partition,
        Nat.card (LRTableau (ofPartition μ) (ofPartition κ) (ofPartition ν)) •
          (of _ p.1 (stableSchur R μ) ⊗ₜ[R] of _ p.2 (stableSchur R ν)) := by
  rw [comul_of_eq_sum_stableSchur_tmul_skew, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun μ _ => ?_
  have h : n - i + (ofPartition μ).card = (ofPartition κ).card := by
    rw [card_ofPartition, card_ofPartition]
    exact Nat.sub_add_cancel (Finset.mem_range_succ_iff.mp hi)
  simp only [← skewSchur_ofPartition, skewSchur_eq_sum_natCard_lrTableau h, tmul_sum, tmul_smul]

end TauCeti.SymmetricFunction
