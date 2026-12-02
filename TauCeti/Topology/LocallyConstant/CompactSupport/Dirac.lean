/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.LocallyConstant.CompactSupport.OpenClosed
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Dirac functionals on locally constant functions with compact support

For a point `x` of a topological space `X` and an `R`-module `M`, evaluation at `x` is an
`R`-linear map `δ_x : C_c^∞(X, M) → M`, `f ↦ f(x)` (`LocallyConstant.compactlySupported.dirac`);
for `M = R` it is the Dirac distribution at `x`, a linear functional on the test functions.

A locally constant function vanishing at `x` vanishes on a neighbourhood of `x`. So in a Hausdorff
space the kernel of `δ_x` is the space of test functions supported away from `x`, the image of
extension by zero from the open set `X ∖ {x}`
(`LocallyConstant.compactlySupported.ker_dirac`); this is the open-closed exact sequence for the
closed set `{x}`. In an l-space (Hausdorff, locally compact and totally disconnected), `δ_x` is
surjective. Dualising, the linear functionals on `C_c^∞(X, R)` that vanish on every test function
supported away from `x`, the distributions supported at `x`, are exactly the multiples of `δ_x`
(`LocallyConstant.compactlySupported.dualAnnihilator_range_extendByZero_compl_singleton`). This
differs from the real case, where the derivatives of the Dirac distribution are supported at a
point as well; on the Schwartz–Bruhat space of a nonarchimedean local field it is the
classification of the distributions supported at `0`.

## Main definitions

* `LocallyConstant.compactlySupported.dirac R M x`: evaluation `δ_x : C_c^∞(X, M) → M` at `x`.

## Main results

* `LocallyConstant.compactlySupported.ker_dirac`: in a Hausdorff space, `ker δ_x` is the image of
  extension by zero from `X ∖ {x}`.
* `LocallyConstant.compactlySupported.dirac_surjective`: in an l-space, `δ_x` is surjective.
* `LocallyConstant.compactlySupported.dualAnnihilator_range_extendByZero_compl_singleton`: in an
  l-space, the functionals on `C_c^∞(X, R)` vanishing on the test functions supported in
  `X ∖ {x}` form the line `R ∙ δ_x`.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.2, Proposition 2, p. 8.
* S. S. Kudla, *Tate's thesis*, in *An introduction to the Langlands program*, Birkhäuser, 2003,
  Chapter 6, §3, pp. 115–116.
-/

public section

open Function Set

namespace LocallyConstant.compactlySupported

variable {R X M : Type*} [TopologicalSpace X]

section Semiring

variable [Semiring R] [AddCommMonoid M] [Module R M]

variable (R M) in
/-- **The Dirac functional** `δ_x f = f(x)`: evaluation at a point `x`, as a linear map
`C_c^∞(X, M) → M`. For `M = R` it is the Dirac distribution at `x`. -/
def dirac (x : X) : compactlySupported R X M →ₗ[R] M :=
  (evalₗ R x).domRestrict (compactlySupported R X M)

@[simp]
theorem dirac_apply (x : X) (f : compactlySupported R X M) :
    dirac R M x f = (f : LocallyConstant X M) x :=
  (rfl)

/-- **The kernel of `δ_x`.** In a Hausdorff space, a test function vanishes at `x` exactly when it
is the extension by zero of a test function on `X ∖ {x}`. -/
theorem ker_dirac [T2Space X] (x : X) :
    LinearMap.ker (dirac R M x) =
      LinearMap.range (extendByZero R M (isOpen_compl_singleton (x := x))) := by
  rw [← (exact_extendByZero_restrict (R := R) (M := M) isOpen_compl_singleton).linearMap_ker_eq]
  ext f
  rw [LinearMap.mem_ker, LinearMap.mem_ker, dirac_apply]
  constructor
  · intro hf
    refine compactlySupported.ext fun z => ?_
    -- The closed set `({x}ᶜ)ᶜ` is the point `x`.
    obtain ⟨z, hz⟩ := z
    rw [compl_compl, mem_singleton_iff] at hz
    subst hz
    simpa using hf
  · intro hf
    simpa using congr_arg (fun g : compactlySupported R (({x}ᶜ)ᶜ : Set X) M =>
      g.val (⟨x, by simp⟩ : (({x}ᶜ)ᶜ : Set X))) hf

/-- In an l-space every value is taken at `x` by some test function: `δ_x` is surjective. -/
theorem dirac_surjective [T2Space X] [WeaklyLocallyCompactSpace X] [TotallyDisconnectedSpace X]
    (x : X) : Surjective (dirac R M x) := by
  intro m
  -- Extend the constant function `m` on the closed point `{x}`.
  obtain ⟨f, hf⟩ := restrict_surjective (R := R) (M := M) (isClosed_singleton (x := x))
    ⟨const _ m, mem_compactlySupported.2 (HasCompactSupport.of_compactSpace _)⟩
  refine ⟨f, ?_⟩
  simpa using congr_arg (fun g : compactlySupported R ({x} : Set X) M =>
    g.val (⟨x, rfl⟩ : ({x} : Set X))) hf

end Semiring

/-- **Distributions supported at a point.** In an l-space `X`, a linear functional on
`C_c^∞(X, R)` vanishing on every test function supported in `X ∖ {x}` is a multiple of the Dirac
functional `δ_x`, and conversely. -/
theorem dualAnnihilator_range_extendByZero_compl_singleton [CommRing R] [T2Space X]
    [WeaklyLocallyCompactSpace X] [TotallyDisconnectedSpace X] (x : X) :
    (LinearMap.range (extendByZero R R (isOpen_compl_singleton (x := x)))).dualAnnihilator =
      R ∙ dirac R R x := by
  rw [← ker_dirac,
    ← LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective _ (dirac_surjective x)]
  ext φ
  rw [LinearMap.mem_range, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨μ, rfl⟩
    -- A linear form `μ` on `R` is multiplication by `μ 1`.
    refine ⟨μ 1, LinearMap.ext fun f => ?_⟩
    simp
  · rintro ⟨c, rfl⟩
    exact ⟨c • LinearMap.id, LinearMap.ext fun f => by simp⟩

end LocallyConstant.compactlySupported
