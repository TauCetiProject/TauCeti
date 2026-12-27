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

([Kat70, Proposition 5.2]).

## Main results

* `TauCeti.ModuleConnection.pCurvature_quotient_mk`:
  `(c.quotient N hN).pCurvature p D (Submodule.Quotient.mk m) =`
  `Submodule.Quotient.mk (c.pCurvature p D m)`.
* `TauCeti.ModuleConnection.pCurvature_quotient_eq_zero_iff`:
  `(c.quotient N hN).pCurvature p D = 0 ↔ ∀ m, c.pCurvature p D m ∈ N`.

For a horizontal subquotient, `IsHorizontal.pCurvature_eq_zero_iff_of_subquotient` tests
vanishing on the quotient by a shift condition on the ambient module.

## References

* [Kat70] N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39**
  (1970), 175–232, Proposition 5.2.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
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

/-- The `p`-curvature of `c.quotient N hN` along `D` vanishes if and only if `c.pCurvature p D`
maps `M` into `N`. -/
theorem pCurvature_quotient_eq_zero_iff (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (N : Submodule A M) (hN : ∀ n ∈ N, N.mkQ.rTensor Ω[A⁄R] (c n) = 0)
    (p : ℕ) [ExpChar A p] (D : Derivation R A A) :
    (c.quotient N hN).pCurvature p D = 0 ↔ ∀ m : M, c.pCurvature p D m ∈ N := by
  simpa only [Submodule.ker_mkQ] using
    (c.isHorizontal_mkQ N hN).pCurvature_eq_zero_iff_of_surjective N.mkQ_surjective p D

/-- For a horizontal map `i` and a horizontal surjection `q` out of the same module,
with `ker i ≤ ker q`, the `p`-curvature on the quotient vanishes exactly when the ambient
`p`-curvature carries the image of `i` into the image of the kernel of `q`. For consecutive
filtration steps this is the shift criterion of Katz, Corollary 5.5. -/
theorem IsHorizontal.pCurvature_eq_zero_iff_of_subquotient
    {N L : Type*} [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    [AddCommGroup L] [Module A L] [Module R L] [IsScalarTower R A L]
    {c : ModuleConnection (KaehlerDifferential.D R A) M}
    {cN : ModuleConnection (KaehlerDifferential.D R A) N}
    {cL : ModuleConnection (KaehlerDifferential.D R A) L}
    {i : M →ₗ[A] N} {q : M →ₗ[A] L} (hi : c.IsHorizontal cN i) (hq : c.IsHorizontal cL q)
    (hker : LinearMap.ker i ≤ LinearMap.ker q) (hs : Function.Surjective q)
    (p : ℕ) [ExpChar A p] (D : Derivation R A A) :
    cL.pCurvature p D = 0 ↔
      (LinearMap.range i).map (cN.pCurvature p D) ≤ (LinearMap.ker q).map i := by
  rw [hq.pCurvature_eq_zero_iff_of_surjective hs, Submodule.map_le_iff_le_comap]
  constructor
  · rintro h _ ⟨m, rfl⟩
    exact ⟨_, h m, (hi.pCurvature p D m).symm⟩
  · intro h m
    obtain ⟨x, hx, he⟩ := h (LinearMap.mem_range_self i m)
    have hsub : c.pCurvature p D m - x ∈ LinearMap.ker i := by
      rw [LinearMap.mem_ker, map_sub, he, hi.pCurvature p D m, sub_self]
    simpa using (LinearMap.ker q).add_mem (hker hsub) hx

end TauCeti.ModuleConnection
