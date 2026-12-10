/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Topology
public import Mathlib.RingTheory.AdicCompletion.Algebra

import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Cyclotomic completions are not ideal-adic completions

For finite `S` the cyclotomic completion `R[q]^S` is the adic completion of `R[q]` at the product
of the cyclotomic polynomials `Φ_n`, `n ∈ S` (`TauCeti.CycloCompletion.isAdic_span_cycloProd`).
This file shows that nothing of the kind survives for infinite `S`, and that the full completion
is not the completion of `R[q]` at `q` or at `q - 1`.

* Over every nonzero ring `R`, if some `Φ_n` with `n ∈ S` positive is a unit modulo a finitely
  generated ideal `I` of `R[q]`, then no ring homomorphism from the `I`-adic completion of `R[q]`
  to `R[q]^S` restricts to the polynomial map: it would send the unit `Φ_n` to a nonunit. This
  applies to `I = (q)` when `1 ∈ S`, since `q - 1 = Φ_1` is a unit in `R[[q]]`, and to
  `I = (q - 1)` when `6 ∈ S`, since `Φ_6 = 1 + q (q - 1)`.
* Over a characteristic-zero domain `R` and for infinite `S`, every nonzero ideal `I` of `R[q]`
  has an order `n ∈ S` such that no power of `I` lies in `(Φ_n)`: a nonzero polynomial of `I`
  has only finitely many roots of unity as roots. Consequently the topology that `R[q]` inherits
  from `R[q]^S` is not the `I`-adic topology of any ideal `I`, so no ideal-adic completion of
  `R[q]` is topologically isomorphic to `R[q]^S` through the polynomial map, and `R[q]^S` is not
  an adic ring: its topology is `J`-adic for some ideal `J` exactly when `S` is finite.

## Main results

* `TauCeti.CycloCompletion.ringHom_comp_algebraMap_ne_fromPoly`: the unit criterion for
  finitely generated ideals, with the cases
  `TauCeti.CycloCompletion.ringHom_comp_algebraMap_ne_fromPoly_span_X` and
  `TauCeti.CycloCompletion.ringHom_comp_algebraMap_ne_fromPoly_span_X_sub_one`.
* `TauCeti.exists_mem_forall_not_pow_le_span_cyclotomic`: no power of a nonzero ideal lies in
  every ideal `(Φ_n)`, `n ∈ S`.
* `TauCeti.CycloCompletion.induced_fromPoly_ne_adicTopology`: the cyclotomic topology on `R[q]`
  is not ideal-adic.
* `TauCeti.CycloCompletion.not_isAdic`, `TauCeti.CycloCompletion.exists_isAdic_iff_finite`:
  `R[q]^S` is an adic ring exactly when `S` is finite.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §3.1 and Proposition 6.1.
-/

public section

open Polynomial
open scoped Topology

namespace TauCeti

open PolyFamilyLimit

variable {R : Type*} [CommRing R] {S : Set ℕ}

namespace CycloCompletion

/-! ### Adic completions in which a cyclotomic polynomial becomes a unit -/

/-- If `Φ_n`, for a positive order `n ∈ S`, is a unit modulo a finitely generated ideal `I` of
`R[q]`, then no ring homomorphism from the `I`-adic completion of `R[q]` to `R[q]^S` restricts to
the polynomial map on `R[q]`: `Φ_n` is a unit in the completion, but not in `R[q]^S`. -/
theorem ringHom_comp_algebraMap_ne_fromPoly [Nontrivial R] {I : Ideal R[X]} (hI : I.FG)
    {n : ℕ} (hn : n ∈ S) (hpos : 0 < n) (hsup : I ⊔ Ideal.span {cyclotomic n R} = ⊤)
    (ψ : AdicCompletion I R[X] →+* CycloCompletion R S) :
    ψ.comp (algebraMap R[X] (AdicCompletion I R[X])) ≠ (fromPoly R S).toRingHom := by
  intro hψ
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top (x := (1 : R[X])))
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  have := AdicCompletion.isAdicComplete_self I hI
  -- `c Φ_n = 1 - a` with `a ∈ I` becomes a unit in the completion, where `I` is in the radical.
  have hunit : IsUnit (algebraMap R[X] (AdicCompletion I R[X]) (c * cyclotomic n R)) := by
    refine Ideal.isUnit_of_sub_one_mem_jacobson _ ?_
    rw [← map_one (algebraMap R[X] (AdicCompletion I R[X])), ← map_sub,
      show c * cyclotomic n R - 1 = -a by rw [← hab]; ring, map_neg, neg_mem_iff]
    exact IsAdicComplete.le_jacobson _ (Ideal.mem_map_of_mem _ ha)
  have h := hunit.map ψ
  rw [← RingHom.comp_apply, hψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul] at h
  exact not_isUnit_fromPoly_cyclotomic hn hpos (isUnit_of_mul_isUnit_right h)

/-- If `1 ∈ S` and `R` is nonzero, no ring homomorphism from the `q`-adic completion of `R[q]` to
`R[q]^S` restricts to the polynomial map, since `q - 1 = Φ_1` is a unit in the former. -/
theorem ringHom_comp_algebraMap_ne_fromPoly_span_X [Nontrivial R] (h1 : 1 ∈ S)
    (ψ : AdicCompletion (Ideal.span {(X : R[X])}) R[X] →+* CycloCompletion R S) :
    ψ.comp (algebraMap R[X] _) ≠ (fromPoly R S).toRingHom := by
  refine ringHom_comp_algebraMap_ne_fromPoly (Submodule.fg_span_singleton _) h1 one_pos ?_ ψ
  rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
  refine ⟨X, Ideal.mem_span_singleton_self _, -(X - 1), ?_, by ring⟩
  rw [neg_mem_iff, ← cyclotomic_one]
  exact Ideal.mem_span_singleton_self _

/-- If `6 ∈ S` and `R` is nonzero, no ring homomorphism from the `(q - 1)`-adic completion of
`R[q]` to `R[q]^S` restricts to the polynomial map, since `Φ_6 = 1 + q (q - 1)` is a unit in the
former. -/
theorem ringHom_comp_algebraMap_ne_fromPoly_span_X_sub_one [Nontrivial R] (h6 : 6 ∈ S)
    (ψ : AdicCompletion (Ideal.span {(X - 1 : R[X])}) R[X] →+* CycloCompletion R S) :
    ψ.comp (algebraMap R[X] _) ≠ (fromPoly R S).toRingHom := by
  refine ringHom_comp_algebraMap_ne_fromPoly (Submodule.fg_span_singleton _) h6 (by norm_num) ?_ ψ
  rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
  refine ⟨-(X * (X - 1)), ?_, cyclotomic 6 R, Ideal.mem_span_singleton_self _, ?_⟩
  · exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  · rw [cyclotomic_six]
    ring

/-- An index `f` of `R[q]^S` lying in an ideal `I` of `R[q]` makes `I` nonzero. -/
private theorem ne_bot_of_mem [Nontrivial R] (f : cycloIndex R S) {I : Ideal R[X]}
    (hf : (f : R[X]) ∈ I) : I ≠ ⊥ :=
  fun hI ↦ (cycloIndex.monic f).ne_zero (by rwa [hI, Ideal.mem_bot] at hf)

end CycloCompletion

/-! ### Characteristic zero: no ideal-power filtration is cyclotomic -/

section CharZero

variable [IsDomain R] [CharZero R]

/-- Over a characteristic-zero domain and for infinite `S`, every nonzero ideal `I` of `R[q]` has
an order `n ∈ S` such that no power of `I` lies in the ideal `(Φ_n)`. -/
theorem exists_mem_forall_not_pow_le_span_cyclotomic (hS : S.Infinite) {I : Ideal R[X]}
    (hI : I ≠ ⊥) : ∃ n ∈ S, ∀ k, ¬I ^ k ≤ Ideal.span {cyclotomic n R} := by
  obtain ⟨g, hgI, hg⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨n, hnS, hn⟩ := (hS.sdiff (finite_setOf_cyclotomic_dvd_pow hg)).nonempty
  exact ⟨n, hnS, fun k hk ↦ hn ⟨k, Ideal.mem_span_singleton.mp (hk (Ideal.pow_mem_pow hgI k))⟩⟩

namespace CycloCompletion

/-- Over a characteristic-zero domain and for infinite `S`, the topology on `R[q]` induced from
`R[q]^S` along the polynomial map is not the `I`-adic topology of any ideal `I`: the ideals
`(f)`, `f ∈ cycloIndex R S`, and the powers of `I` are never mutually cofinal. Hence no
`I`-adic completion of `R[q]` whose topology induces the `I`-adic topology on `R[q]` is
topologically isomorphic to `R[q]^S` compatibly with the polynomial maps. -/
theorem induced_fromPoly_ne_adicTopology (hS : S.Infinite) (I : Ideal R[X]) :
    TopologicalSpace.induced (fromPoly R S) inferInstance ≠ I.adicTopology := by
  intro h
  have hmem (s : Set R[X]) : s ∈ @nhds R[X] I.adicTopology 0 ↔
      ∃ f : cycloIndex R S, (Ideal.span {(f : R[X])} : Set R[X]) ⊆ s := by
    rw [← h, nhds_induced, map_zero, ((hasBasis_nhds_zero R S).comap _).mem_iff]
    simp [← comap_fromPoly_ker_proj, Ideal.coe_comap]
  -- The ideal `I = I ^ 1` is open, so it contains some index and is nonzero.
  obtain ⟨f, hf⟩ := (hmem I).mp
    (by simpa using I.hasBasis_nhds_zero_adic.mem_of_mem trivial (i := 1))
  obtain ⟨n, hnS, hn⟩ := exists_mem_forall_not_pow_le_span_cyclotomic hS
    (ne_bot_of_mem f (hf (Ideal.mem_span_singleton_self _)))
  -- The ideal `(Φ_n)` is open, so it contains a power of `I`.
  obtain ⟨k, -, hk⟩ := I.hasBasis_nhds_zero_adic.mem_iff.mp
    ((hmem _).mpr ⟨⟨_, cyclotomic_mem_cycloIndex hnS⟩, subset_rfl⟩)
  exact hn k hk

/-- Over a characteristic-zero domain and for infinite `S`, the topology of `R[q]^S` is not the
`J`-adic topology of any ideal `J`. -/
theorem not_isAdic (hS : S.Infinite) (J : Ideal (CycloCompletion R S)) : ¬IsAdic J := by
  intro hJ
  obtain ⟨hopen, hbasis⟩ := isAdic_iff.mp hJ
  -- The open ideal `J` contains a projection kernel, so its preimage in `R[q]` is nonzero.
  obtain ⟨f, -, hf⟩ := (hasBasis_nhds_zero R S).mem_iff.mp
    ((hopen 1).mem_nhds (by simp))
  have hfJ : (f : R[X]) ∈ J.comap (fromPoly R S) := by
    rw [Ideal.mem_comap]
    simpa using hf (show fromPoly R S (f : R[X]) ∈ RingHom.ker (proj f) by simp [RingHom.mem_ker])
  obtain ⟨n, hnS, hn⟩ := exists_mem_forall_not_pow_le_span_cyclotomic hS (ne_bot_of_mem f hfJ)
  -- Some power of `J` lies in the open kernel of the projection to `R[q]/(Φ_n)`.
  let g : cycloIndex R S := ⟨_, cyclotomic_mem_cycloIndex hnS⟩
  obtain ⟨k, hk⟩ := hbasis _ ((hasBasis_nhds_zero R S).mem_of_mem (i := g) trivial)
  exact hn k ((Ideal.le_comap_pow _ k).trans
    ((Ideal.comap_mono fun _ hx ↦ hk hx).trans_eq (comap_fromPoly_ker_proj g)))

/-- Over a characteristic-zero domain, the topology of `R[q]^S` is `J`-adic for some ideal `J`
exactly when `S` is finite. -/
theorem exists_isAdic_iff_finite : (∃ J : Ideal (CycloCompletion R S), IsAdic J) ↔ S.Finite :=
  ⟨fun ⟨J, hJ⟩ ↦ Set.not_infinite.mp fun hS ↦ not_isAdic hS J hJ,
    fun hS ↦ ⟨_, isAdic_span_cycloProd hS⟩⟩

end CycloCompletion

end CharZero

end TauCeti
