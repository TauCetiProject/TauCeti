/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.Algebra.Support

/-!
# Compact support of real and imaginary parts

The real and imaginary parts of a compactly supported complex-valued function are compactly
supported, as instances of Mathlib's `HasCompactSupport.comp_left`, since `Complex.re` and
`Complex.im` vanish at `0`.

## Main results

* `HasCompactSupport.re`, `HasCompactSupport.im`: the real and imaginary parts of a compactly
  supported function `X → ℂ` are compactly supported.
-/

public section

variable {X : Type*} [TopologicalSpace X] {f : X → ℂ}

/-- The real part of a compactly supported complex function is compactly supported. -/
theorem HasCompactSupport.re (hf : HasCompactSupport f) : HasCompactSupport fun x ↦ (f x).re :=
  hf.comp_left Complex.zero_re

/-- The imaginary part of a compactly supported complex function is compactly supported. -/
theorem HasCompactSupport.im (hf : HasCompactSupport f) : HasCompactSupport fun x ↦ (f x).im :=
  hf.comp_left Complex.zero_im
