/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.FunctorTensor
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension

/-!
# Flat values of the generic-ring and exterior-algebra functors on Hodge–Tate pairs

On Hodge–Tate pairs `P = (S, M)` (with `T = S[1/p]` and `M = Tⁿ`), the functors
`TauCeti.PadicTest.HodgeTatePair.genericAddCommGrp` (`P ↦ T`) and
`TauCeti.PadicTest.HodgeTatePair.exteriorAlg` (`P ↦ ⋀_T M`) have flat values, so the external
products of `Ext` classes of these functors are defined. The generic ring `T` is flat over `ℤ`
by `TauCeti.PadicTest.flat_int_genericRing`, and `⋀_T M` is a free `T`-module by
`TauCeti.ExteriorAlgebra.instFree`, hence flat over `ℤ` too.

## Main results

* `CategoryTheory.Functor.HasFlatValues` instances for `genericAddCommGrp p R` and
  `exteriorAlg p R`.
-/

public section

universe u

open CategoryTheory

namespace TauCeti.PadicTest.HodgeTatePair

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

/-- `genericAddCommGrp p R` has flat values. -/
instance : (genericAddCommGrp p R).HasFlatValues :=
  ⟨fun P ↦ PadicTest.flat_int_genericRing P.test⟩

/-- `exteriorAlg p R` has flat values. -/
instance : (exteriorAlg p R).HasFlatValues :=
  ⟨fun P ↦ by
    -- `Module.Flat.trans` is applied to a general ring `S`: for `S = T`, a localization, the
    -- scalar tower `ℤ → T → ⋀ M` is not found by instance search.
    have key (S N : Type u) [CommRing S] [AddCommGroup N] [Module S N] [Module.Flat ℤ S]
        [Module.Flat S N] : Module.Flat ℤ N :=
      Module.Flat.trans ℤ S N
    have : Module.Flat ℤ P.GenericRing := PadicTest.flat_int_genericRing P.test
    exact key P.GenericRing (ExteriorAlgebra P.GenericRing P.FreeModule)⟩

end TauCeti.PadicTest.HodgeTatePair
