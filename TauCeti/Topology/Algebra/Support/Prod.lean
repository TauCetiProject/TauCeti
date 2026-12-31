/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
import TauCeti.Topology.Algebra.Support

/-!
# Topological support of a product of functions of two variables

The function `(x, y) ↦ χ x * ζ y` on `X × Y` is supported in `tsupport χ ×ˢ tsupport ζ`, and it
has compact support when `χ` and `ζ` do. This is the multiplicative counterpart of
`TauCeti.tsupport_snd_smul_fst_subset`, for instance for space-time test functions `χ(t) ζ(x)`.

## Main results

* `TauCeti.tsupport_fst_mul_snd_subset`: the topological support of `(x, y) ↦ χ x * ζ y` lies in
  `tsupport χ ×ˢ tsupport ζ`.
* `TauCeti.hasCompactSupport_fst_mul_snd`: `(x, y) ↦ χ x * ζ y` has compact support when `χ` and
  `ζ` do.
* `ContinuousOn.continuous_uncurry_smul_smul`: `(x, y) ↦ K x y • f y • g x` is continuous if `K` is
  continuous off the diagonal and the continuous functions `f`, `g` have disjoint supports.
* `ContinuousOn.continuous_and_hasCompactSupport_kernel_mul_mul`: if moreover `f` and `g` have
  compact supports, then `(x, y) ↦ K x y * f y * g x` is continuous with compact support.
-/

public section

open Function Set

namespace TauCeti

variable {X Y R : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MulZeroClass R]

/-- The topological support of the product `(x, y) ↦ χ x * ζ y` lies in
`tsupport χ ×ˢ tsupport ζ`. -/
theorem tsupport_fst_mul_snd_subset (χ : X → R) (ζ : Y → R) :
    tsupport (fun p : X × Y ↦ χ p.1 * ζ p.2) ⊆ tsupport χ ×ˢ tsupport ζ :=
  closure_minimal (fun _ hp ↦ ⟨subset_tsupport _ (left_ne_zero_of_mul hp),
    subset_tsupport _ (right_ne_zero_of_mul hp)⟩) ((isClosed_tsupport _).prod (isClosed_tsupport _))

/-- The product `(x, y) ↦ χ x * ζ y` of compactly supported functions has compact support. -/
theorem hasCompactSupport_fst_mul_snd {χ : X → R} {ζ : Y → R} (hχc : HasCompactSupport χ)
    (hζc : HasCompactSupport ζ) : HasCompactSupport (fun p : X × Y ↦ χ p.1 * ζ p.2) :=
  (hχc.prod hζc).of_isClosed_subset (isClosed_tsupport _) (tsupport_fst_mul_snd_subset χ ζ)

/-- If `K` is continuous off the diagonal and the continuous functions `f`, `g` have disjoint
topological supports, then `(x, y) ↦ K x y • f y • g x` is continuous: it vanishes near the
diagonal, where `K` may be singular. -/
theorem _root_.ContinuousOn.continuous_uncurry_smul_smul {𝕜 S M : Type*} [TopologicalSpace 𝕜]
    [TopologicalSpace S] [TopologicalSpace M] [Zero S] [Zero M] [SMulWithZero S M]
    [ContinuousSMul S M] [SMulZeroClass 𝕜 M] [ContinuousSMul 𝕜 M] {K : X → X → 𝕜} {f : X → S}
    {g : X → M} (hK : ContinuousOn (uncurry K) {p : X × X | p.1 ≠ p.2}) (hf : Continuous f)
    (hg : Continuous g) (hdisj : Disjoint (tsupport f) (tsupport g)) :
    Continuous (uncurry fun x y ↦ K x y • f y • g x) :=
  ((hf.comp continuous_snd).smul (hg.comp continuous_fst)).smul_of_continuousOn_of_tsupport_subset
    ((tsupport_snd_smul_fst_subset f g).trans
      (prod_subset_compl_diagonal_iff_disjoint.2 hdisj.symm)) hK

/-- If `K` is continuous off the diagonal and the continuous functions `f`, `g` have compact,
disjoint topological supports, then `(x, y) ↦ K x y * f y * g x` is continuous and has compact
support. -/
theorem _root_.ContinuousOn.continuous_and_hasCompactSupport_kernel_mul_mul {M : Type*}
    [SemigroupWithZero M] [TopologicalSpace M] [ContinuousMul M] {K : X → X → M} {f g : X → M}
    (hK : ContinuousOn (uncurry K) {p : X × X | p.1 ≠ p.2}) (hfc : Continuous f)
    (hgc : Continuous g) (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hdisj : Disjoint (tsupport f) (tsupport g)) :
    Continuous (uncurry fun x y ↦ K x y * f y * g x) ∧
      HasCompactSupport (uncurry fun x y ↦ K x y * f y * g x) := by
  refine ⟨by simpa only [smul_eq_mul, ← mul_assoc] using
    hK.continuous_uncurry_smul_smul hfc hgc hdisj, (hg.prod hf).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal (fun p hp ↦ ?_)
        ((isClosed_tsupport g).prod (isClosed_tsupport f)))⟩
  exact ⟨subset_tsupport _ (right_ne_zero_of_mul hp),
    subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hp))⟩

end TauCeti
