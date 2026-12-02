/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.LocallyConstant.CompactSupport.OpenClosed
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Evaluation of locally constant functions with compact support

For a topological space `X`, a point `x : X` and an `R`-module `M`, evaluation at `x` is an
`R`-linear map `C_c^∞(X, M) → M` (`LocallyConstant.compactlySupported.evalₗ R M x`). For `M = R`
it is the Dirac functional `δ_x` on the test functions `C_c^∞(X, R)`.

A functional that vanishes on every test function vanishing at `x` is a multiple of `δ_x`: the
annihilator of the kernel of `δ_x` is the line `R ∙ δ_x`
(`LocallyConstant.compactlySupported.dualAnnihilator_ker_evalₗ`). This holds with no hypothesis on
`X`. When some test function does not vanish at `x`, the indicator of its support, a compact clopen
set, is a test function equal to `1` at `x`, so `δ_x` is surjective and its kernel is a hyperplane;
otherwise `δ_x = 0` and its kernel is everything. On an l-space, for instance a nonarchimedean
local field, the test functions vanishing at `x` are those supported in `X ∖ {x}`, so this
classifies the distributions supported at a point.

A locally constant function vanishing at `x` vanishes on a neighbourhood of `x`. So in a Hausdorff
space the kernel of `δ_x` is the space of test functions supported away from `x`, the image of
extension by zero from the open set `X ∖ {x}` (`LocallyConstant.compactlySupported.ker_evalₗ`);
this is the open-closed exact sequence for the closed set `{x}`. Hence the functionals vanishing
on every test function supported in `X ∖ {x}` are the multiples of `δ_x`. This differs from the
real case, where the derivatives of the Dirac distribution are supported at a point as well.

## Main definitions

* `LocallyConstant.compactlySupported.evalₗ R M x`: evaluation at `x` on `C_c^∞(X, M)`.

## Main results

* `LocallyConstant.compactlySupported.exists_evalₗ_eq_one`: if some test function does not vanish
  at `x`, some test function equals `1` at `x`.
* `LocallyConstant.compactlySupported.dualAnnihilator_ker_evalₗ`: the functionals vanishing on the
  test functions vanishing at `x` are the multiples of `δ_x`.
* `LocallyConstant.compactlySupported.ker_evalₗ`: in a Hausdorff space, `ker δ_x` is the image of
  extension by zero from `X ∖ {x}`.
* `LocallyConstant.compactlySupported.evalₗ_surjective`: in an l-space, `δ_x` is surjective.
* `LocallyConstant.compactlySupported.dualAnnihilator_range_extendByZero_compl_singleton`: in a
  Hausdorff space, the functionals on `C_c^∞(X, R)` vanishing on the test functions supported in
  `X ∖ {x}` form the line `R ∙ δ_x`.

## References

* S. S. Kudla, *Tate's thesis*, in J. Bernstein and S. Gelbart, eds., *An Introduction to the
  Langlands Program*, §3, p. 113, case (i) of the distributions supported at `0`.
* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.2, Proposition 2, p. 8.
-/

public section

open Function Set

namespace LocallyConstant.compactlySupported

variable {R X M : Type*} [TopologicalSpace X]

section Semiring

variable [Semiring R] [AddCommMonoid M] [Module R M]

variable (R M) in
/-- **Evaluation at a point** `x`, as an `R`-linear map `C_c^∞(X, M) → M`. For `M = R` it is the
Dirac functional `δ_x` on the test functions `C_c^∞(X, R)`. -/
def evalₗ (x : X) : compactlySupported R X M →ₗ[R] M :=
  LocallyConstant.evalₗ R x ∘ₗ (compactlySupported R X M).subtype

@[simp]
theorem evalₗ_apply (x : X) (f : compactlySupported R X M) :
    evalₗ R M x f = (f : LocallyConstant X M) x :=
  (rfl)

/-- If some scalar test function does not vanish at `x`, then the indicator of its support, a
compact clopen set, is a test function equal to `1` at `x`. -/
theorem exists_evalₗ_eq_one {x : X} {f : compactlySupported R X R} (hf : evalₗ R R x f ≠ 0) :
    ∃ g : compactlySupported R X R, evalₗ R R x g = 1 := by
  have hK := (f : LocallyConstant X R).isClopen_support
  have hx : x ∈ support (f : LocallyConstant X R) := by simpa [Function.mem_support] using hf
  exact ⟨⟨(const X 1).indicator hK, indicator_mem_compactlySupported _ hK
    (hasCompactSupport_iff_isCompact_support.1 (mem_compactlySupported.1 f.property))⟩, by
      simp [LocallyConstant.indicator_of_mem _ hK hx]⟩

/-- **The kernel of `δ_x`.** In a Hausdorff space, a test function vanishes at `x` exactly when it
is the extension by zero of a test function on `X ∖ {x}`. -/
theorem ker_evalₗ [T2Space X] (x : X) :
    LinearMap.ker (evalₗ R M x) =
      LinearMap.range (extendByZero R M (isOpen_compl_singleton (x := x))) := by
  rw [← (exact_extendByZero_restrict (R := R) (M := M) isOpen_compl_singleton).linearMap_ker_eq]
  ext f
  rw [LinearMap.mem_ker, LinearMap.mem_ker, evalₗ_apply]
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
theorem evalₗ_surjective [T2Space X] [WeaklyLocallyCompactSpace X] [TotallyDisconnectedSpace X]
    (x : X) : Surjective (evalₗ R M x) := by
  intro m
  -- Extend the constant function `m` on the closed point `{x}`.
  obtain ⟨f, hf⟩ := restrict_surjective (R := R) (M := M) (isClosed_singleton (x := x))
    ⟨const _ m, mem_compactlySupported.2 (HasCompactSupport.of_compactSpace _)⟩
  refine ⟨f, ?_⟩
  simpa using congr_arg (fun g : compactlySupported R ({x} : Set X) M =>
    g.val (⟨x, rfl⟩ : ({x} : Set X))) hf

end Semiring

section CommRing

variable [CommRing R]

/-- **Functionals supported at a point.** A functional on the test functions `C_c^∞(X, R)` vanishes
on every test function vanishing at `x` exactly when it is a multiple of the Dirac functional
`δ_x`. -/
theorem dualAnnihilator_ker_evalₗ (x : X) :
    (LinearMap.ker (evalₗ R R x)).dualAnnihilator = R ∙ evalₗ R R x := by
  by_cases h : ∃ f : compactlySupported R X R, evalₗ R R x f ≠ 0
  · -- `δ_x` is surjective, so the annihilator of its kernel is the range of its transpose.
    obtain ⟨f, hf⟩ := h
    obtain ⟨g, hg⟩ := exists_evalₗ_eq_one hf
    have hsurj : Surjective (evalₗ R R x) := fun r => ⟨r • g, by simp [hg]⟩
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective _ hsurj,
      LinearMap.range_dualMap_dual_eq_span_singleton]
  · -- Every test function vanishes at `x`, so both sides are `0`.
    push Not at h
    have h0 : evalₗ R R x = 0 := LinearMap.ext h
    rw [h0, LinearMap.ker_zero, Submodule.dualAnnihilator_top, Submodule.span_zero_singleton]

/-- **Distributions supported at a point.** In a Hausdorff space `X`, a linear functional on
`C_c^∞(X, R)` vanishing on every test function supported in `X ∖ {x}` is a multiple of the Dirac
functional `δ_x`, and conversely. -/
theorem dualAnnihilator_range_extendByZero_compl_singleton [T2Space X] (x : X) :
    (LinearMap.range (extendByZero R R (isOpen_compl_singleton (x := x)))).dualAnnihilator =
      R ∙ evalₗ R R x := by
  rw [← ker_evalₗ, dualAnnihilator_ker_evalₗ]

end CommRing

end LocallyConstant.compactlySupported
