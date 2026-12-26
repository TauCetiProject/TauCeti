/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Cardinal.Mahlo
public import TauCeti.SetTheory.Cardinal.Measurable.Basic
import TauCeti.SetTheory.Cardinal.Measurable.Normal

/-!
# Measurable cardinals are Mahlo

A measurable cardinal carries a normal ultrafilter. The regular cardinals below it belong to that
ultrafilter, and the sets of a normal ultrafilter are stationary, so the cardinal is Mahlo.

## Main results

* `Cardinal.IsMeasurable.isMahlo`: measurable cardinals are Mahlo.

## References

* T. Jech, *Set Theory*, Chapter 10.
* A. Kanamori, *The Higher Infinite*, §5.
-/

public section

universe u

namespace Cardinal

variable {κ : Cardinal.{u}}

/-- **A measurable cardinal is Mahlo.** -/
theorem IsMeasurable.isMahlo (h : κ.IsMeasurable) : κ.IsMahlo := by
  obtain ⟨U, hU⟩ := h.exists_isNormal
  exact ⟨h.isInaccessible, hU.isStationary_of_mem hU.eventually_isRegular⟩

end Cardinal
