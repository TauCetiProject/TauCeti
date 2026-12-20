/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Quotient
public import TauCeti.RingTheory.Derivation.PCurvature.Basic

/-!
# `p`-curvature of quotient connections

For a connection `c : ModuleConnection (KaehlerDifferential.D R A) M` and a horizontal submodule
`N : Submodule A M` (`∀ n ∈ N, N.mkQ.rTensor Ω[A⁄R] (c n) = 0`), the `p`-curvature of the quotient
connection `c.quotient N hN` is induced by the `p`-curvature of `c`:

`(c.quotient N hN).pCurvature p D (N.mkQ m) = N.mkQ (c.pCurvature p D m)`

([Kat70, Corollary 5.5], [Kat72, (3.1.2)]).

## Main results

* `TauCeti.ModuleConnection.pCurvature_quotient_mk`:
  `(c.quotient N hN).pCurvature p D (Submodule.Quotient.mk m) =`
  `Submodule.Quotient.mk (c.pCurvature p D m)`.
* `TauCeti.ModuleConnection.pCurvature_quotient_eq_zero_iff`:
  `(c.quotient N hN).pCurvature p D = 0 ↔ ∀ m, c.pCurvature p D m ∈ N`.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39** (1970),
  Corollary 5.5.
* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), (3.1.2).
-/

public section

open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- The `p`-curvature of `c.quotient N hN` is induced by `c.pCurvature p D`. -/
@[simp↓]
theorem pCurvature_quotient_mk (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (N : Submodule A M) (hN : ∀ n ∈ N, N.mkQ.rTensor Ω[A⁄R] (c n) = 0)
    (p : ℕ) [ExpChar A p] (D : Derivation R A A) (m : M) :
    (c.quotient N hN).pCurvature p D (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (c.pCurvature p D m) :=
  (c.isHorizontal_mkQ N hN).pCurvature p D m

/-- The `p`-curvature of `c.quotient N hN` vanishes if and only if `c.pCurvature p D` maps `M` into
`N`. -/
theorem pCurvature_quotient_eq_zero_iff (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (N : Submodule A M) (hN : ∀ n ∈ N, N.mkQ.rTensor Ω[A⁄R] (c n) = 0)
    (p : ℕ) [ExpChar A p] (D : Derivation R A A) :
    (c.quotient N hN).pCurvature p D = 0 ↔ ∀ m : M, c.pCurvature p D m ∈ N := by
  constructor
  · intro h m
    have hm := LinearMap.congr_fun h (Submodule.Quotient.mk m)
    rw [pCurvature_quotient_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at hm
    exact hm
  · intro h
    refine LinearMap.ext fun q ↦ ?_
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective N q
    rw [Submodule.mkQ_apply, pCurvature_quotient_mk, LinearMap.zero_apply,
      Submodule.Quotient.mk_eq_zero]
    exact h m

end TauCeti.ModuleConnection
