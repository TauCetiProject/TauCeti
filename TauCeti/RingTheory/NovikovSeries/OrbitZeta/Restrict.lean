/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.OrbitZeta.Basic

/-!
# Orbit zeta functions of subfamilies of orbits

Let `γ : ι → H` be the classes of a family of primitive periodic orbits, of positive periods with
only finitely many below each cutoff, and let `ε i n` be the sign of the `n`-fold iterate of the
`i`-th orbit. A subfamily of the orbits, given by an injective map `e : ι' → ι`, has the orbit zeta
function `orbitZeta K N (γ ∘ e) (ε ∘ e)`. If every orbit left out has period at least `c`, then all
its iterates have period at least `c`, so the two orbit zeta functions agree in every period below
`c` (`TauCeti.NovikovSeries.orbitZeta_sub_orbitZeta_comp_mem_periodFiltration`). This is how an
orbit zeta function built from the orbits of period at most a cutoff is compared with the one built
from more orbits.

The orbit logarithm of the subfamily is the orbit logarithm of the whole family with the signs of
the orbits left out set to zero, and orbit zeta functions whose signs agree below `c` agree below
`c` (`TauCeti.NovikovSeries.orbitZeta_sub_orbitZeta_mem_periodFiltration`).
-/

public section

noncomputable section

open Filter Function Set

namespace TauCeti.NovikovSeries

variable {ι ι' H : Type*} [AddCommMonoid H] {N : H →+ ℝ} {γ : ι → H} {K : Type*} [CommRing K]
  [Algebra ℚ K]

open scoped Classical in
/-- The orbit logarithm of a subfamily of orbits, given by an injective map `e : ι' → ι`, is the
orbit logarithm of the whole family with the signs of the orbits outside the range of `e` set to
zero. -/
theorem orbitLog_comp_eq_orbitLog_ite (hpos : ∀ i, 0 < N (γ i))
    (hfin : Tendsto (fun i ↦ N (γ i)) cofinite atTop) {e : ι' → ι} (he : Injective e)
    (ε : ι → ℕ → ℤ) :
    orbitLog K N (γ ∘ e) (fun i ↦ ε (e i)) =
      orbitLog K N γ (fun i n ↦ if i ∈ range e then ε i n else 0) := by
  refine (hasSum_orbitLog (fun i ↦ hpos (e i)) (hfin.comp he.tendsto_cofinite) _).unique ?_
  -- The terms of the orbits outside the range of `e` vanish, so the sum over the subfamily is the
  -- sum over the whole family.
  have h := ((he.prodMap injective_id).hasSum_iff fun p hp ↦ ?_).2
    (hasSum_orbitLog (K := K) hpos hfin (fun i n ↦ if i ∈ range e then ε i n else 0))
  · simpa [comp_def] using h
  · have hi : p.1 ∉ range e := fun ⟨i', hi'⟩ ↦ hp ⟨(i', p.2), Prod.ext hi' rfl⟩
    simp [hi]

/-- **Restricting to a subfamily of orbits changes nothing below the periods left out.** Let `γ`
have positive periods, only finitely many below each cutoff, and let `e : ι' → ι` be injective.
If every orbit outside the range of `e` has period at least `c`, then the orbit zeta function of
the subfamily `γ ∘ e`, with the signs `ε ∘ e`, agrees with that of `γ` in every period below `c`. -/
theorem orbitZeta_sub_orbitZeta_comp_mem_periodFiltration (hpos : ∀ i, 0 < N (γ i))
    (hfin : Tendsto (fun i ↦ N (γ i)) cofinite atTop) {e : ι' → ι} (he : Injective e) {c : ℝ}
    (hc : ∀ i, i ∉ range e → c ≤ N (γ i)) (ε : ι → ℕ → ℤ) :
    orbitZeta K N γ ε - orbitZeta K N (γ ∘ e) (fun i ↦ ε (e i)) ∈ periodFiltration K N c := by
  classical
  rw [orbitZeta_def (γ := γ ∘ e), orbitLog_comp_eq_orbitLog_ite hpos hfin he, ← orbitZeta_def]
  refine orbitZeta_sub_orbitZeta_mem_periodFiltration hpos hfin fun i n hn hnc ↦ ?_
  by_cases hi : i ∈ range e
  · simp [hi]
  · -- An iterate of an orbit left out has period at least `c`.
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    nlinarith [hc i hi, hpos i]

end TauCeti.NovikovSeries
