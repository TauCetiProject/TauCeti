/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.LocallyConstant.CompactSupport.Eval
public import TauCeti.Topology.LocallyConstant.CompactSupport.OpenClosed

/-!
# Dirac functionals on locally constant functions with compact support

For a point `x` of a topological space `X` and an `R`-module `M`, evaluation at `x` is an
`R`-linear map `δ_x : C_c^∞(X, M) → M`, `f ↦ f(x)` (`LocallyConstant.compactlySupported.evalₗ`);
for `M = R` it is the Dirac distribution at `x`, a linear functional on the test functions.

A locally constant function vanishing at `x` vanishes on a neighbourhood of `x`. So in a Hausdorff
space the kernel of `δ_x` is the space of test functions supported away from `x`, the image of
extension by zero from the open set `X ∖ {x}`
(`LocallyConstant.compactlySupported.ker_evalₗ`); this is the open-closed exact sequence for the
closed set `{x}`. In an l-space (Hausdorff, locally compact and totally disconnected), `δ_x` is
surjective. Dualising, the linear functionals on `C_c^∞(X, R)` that vanish on every test function
supported away from `x`, the distributions supported at `x`, are exactly the multiples of `δ_x`
(`LocallyConstant.compactlySupported.dualAnnihilator_range_extendByZero_compl_singleton`). This
differs from the real case, where the derivatives of the Dirac distribution are supported at a
point as well; on the Schwartz–Bruhat space of a nonarchimedean local field it is the
classification of the distributions supported at `0`.

## Main results

* `LocallyConstant.compactlySupported.ker_evalₗ`: in a Hausdorff space, `ker δ_x` is the image of
  extension by zero from `X ∖ {x}`.
* `LocallyConstant.compactlySupported.evalₗ_surjective`: in an l-space, `δ_x` is surjective;
  `evalₗ_ne_zero`: so it is nonzero for a nontrivial module.
* `LocallyConstant.compactlySupported.dualAnnihilator_range_extendByZero_compl_singleton`: in a
  Hausdorff space, the functionals on `C_c^∞(X, R)` vanishing on the test functions supported in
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

variable [T2Space X] [WeaklyLocallyCompactSpace X] [TotallyDisconnectedSpace X]

/-- In an l-space every value is taken at `x` by some test function: `δ_x` is surjective. -/
theorem evalₗ_surjective (x : X) : Surjective (evalₗ R M x) := by
  intro m
  -- Extend the constant function `m` on the closed point `{x}`.
  obtain ⟨f, hf⟩ := restrict_surjective (R := R) (M := M) (isClosed_singleton (x := x))
    ⟨const _ m, mem_compactlySupported.2 (HasCompactSupport.of_compactSpace _)⟩
  refine ⟨f, ?_⟩
  simpa using congr_arg (fun g : compactlySupported R ({x} : Set X) M =>
    g.val (⟨x, rfl⟩ : ({x} : Set X))) hf

/-- In an l-space, evaluation at a point is a nonzero map to a nontrivial module. -/
theorem evalₗ_ne_zero [Nontrivial M] (x : X) : evalₗ R M x ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨f, hf⟩ := evalₗ_surjective (R := R) x m
  rw [h, LinearMap.zero_apply] at hf
  exact hm hf.symm

end Semiring

/-- **Distributions supported at a point.** In a Hausdorff space `X`, a linear functional on
`C_c^∞(X, R)` vanishing on every test function supported in `X ∖ {x}` is a multiple of the Dirac
functional `δ_x`, and conversely. -/
theorem dualAnnihilator_range_extendByZero_compl_singleton [CommRing R] [T2Space X] (x : X) :
    (LinearMap.range (extendByZero R R (isOpen_compl_singleton (x := x)))).dualAnnihilator =
      R ∙ evalₗ R R x := by
  rw [← ker_evalₗ, dualAnnihilator_ker_evalₗ]

end LocallyConstant.compactlySupported
