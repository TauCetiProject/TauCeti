/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Unramified.Locus
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Support
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Cotangent spanning and unramifiedness at a point

For an `R`-algebra `B` and a `B`-algebra `k`, the differentials `1 ⊗ d(b)` span the base-changed
Kähler module `k ⊗[B] Ω[B⁄R]` over `k`. When `k` is a field and this cotangent space has finite
dimension at most `d`, `d` differentials already span it.

In a scalar tower `R → A → B` with `B` of finite type over `A`, if the differentials of elements
coming from `A` span `k ⊗[B] Ω[B⁄R]` at a `k`-point `B → k`, then the surjection
`k ⊗[B] Ω[B⁄R] → k ⊗[B] Ω[B⁄A]` vanishes, forcing `k ⊗[B] Ω[B⁄A] = 0` and hence `B` to be
unramified over `A` at the kernel of `B → k`.

## Main results

* `KaehlerDifferential.span_tmul_differential`: the differentials `1 ⊗ d(b)` span `k ⊗[B] Ω[B⁄R]`
  over `k`.
* `KaehlerDifferential.exists_span_differentials`: if `k ⊗[B] Ω[B⁄R]` has finite dimension at
  most `d` over a field `k`, the differentials of `d` elements of `B` span it.
* `Algebra.isUnramifiedAt_of_span_differentials`: if `B` is of finite type over `A` and the
  differentials of elements from `A` span `k ⊗[B] Ω[B⁄R]`, then `B` is unramified over `A` at the
  prime `PrimeSpectrum.comap (algebraMap B k) ⊥`.
-/

public section

open scoped TensorProduct

namespace KaehlerDifferential

/-- The differentials `1 ⊗ d(b)` of elements of `B` span the base-changed Kähler module
`k ⊗[B] Ω[B⁄R]` over `k`.

Adapted from `New.Variety.span_tmul_differential` in
`grh/src/Lib/General/Geometry/SmoothnessCriterion.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem span_tmul_differential {R B : Type*} (k : Type*) [CommRing R] [CommRing B]
    [CommRing k] [Algebra R B] [Algebra B k] :
    Submodule.span k (Set.range (TensorProduct.mk B k Ω[B⁄R] 1 ∘ D R B)) = ⊤ := by
  simp [Set.range_comp, ← Submodule.baseChange_span, span_range_derivation]

/-- If the relative cotangent space `k ⊗[B] Ω[B⁄R]` at a `k`-point has finite dimension at most
`d` over a field `k`, then the differentials of `d` elements of `B` span it.

Adapted from `New.Variety.exists_span_differentials` in
`grh/src/Lib/General/Geometry/SmoothnessCriterion.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem exists_span_differentials {R B k : Type*} [CommRing R] [CommRing B] [Field k]
    [Algebra R B] [Algebra B k] [Module.Finite k (k ⊗[B] Ω[B⁄R])] {d : ℕ}
    (hle : Module.finrank k (k ⊗[B] Ω[B⁄R]) ≤ d) :
    ∃ z : Fin d → B, Submodule.span k
      (Set.range fun i : Fin d ↦ TensorProduct.mk B k Ω[B⁄R] 1 (D R B (z i))) = ⊤ := by
  let diff : B → k ⊗[B] Ω[B⁄R] := fun y ↦ 1 ⊗ₜ[B] D R B y
  obtain ⟨ι, x, -, hspan, hindep⟩ := exists_linearIndependent' k diff
  have hfin : Finite ι := Cardinal.mk_lt_aleph0_iff.mp <| Cardinal.lift_lt_aleph0.mp <|
    hindep.cardinal_lift_le_rank.trans_lt <|
      Cardinal.lift_lt_aleph0.mpr (Module.rank_lt_aleph0 k (k ⊗[B] Ω[B⁄R]))
  have : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι ≤ d := (hindep.fintype_card_le_finrank).trans hle
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin d) :=
    ⟨(Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)⟩
  obtain ⟨z, rfl⟩ : ∃ z : Fin d → B, z ∘ e = x := e.injective.surjective_comp_right x
  refine ⟨z, top_unique ((hspan.trans (span_tmul_differential k)).ge.trans ?_)⟩
  exact Submodule.span_mono (Set.range_subset_iff.mpr fun i ↦ ⟨e i, rfl⟩)

end KaehlerDifferential

namespace Algebra

open KaehlerDifferential

/-- Let `B` be of finite type over `A` in a scalar tower `R → A → B`. If the differentials of
elements coming from `A` span `k ⊗[B] Ω[B⁄R]` for a `B`-algebra integral domain `k`, then `B` is
unramified over `A` at the prime `PrimeSpectrum.comap (algebraMap B k) ⊥`.

Adapted from `New.Variety.isUnramifiedAt_of_span_differentials` in
`grh/src/Lib/General/Geometry/SmoothnessCriterion.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem isUnramifiedAt_of_span_differentials {R A B k : Type*} {ι : Sort*} [CommRing R]
    [CommRing A] [CommRing B] [CommRing k] [IsDomain k] [Algebra R A] [Algebra A B] [Algebra R B]
    [IsScalarTower R A B] [Algebra B k] [Algebra.FiniteType A B] (x : ι → A)
    (hx : Submodule.span k
      (Set.range fun i : ι ↦ TensorProduct.mk B k Ω[B⁄R] 1 (D R B (algebraMap A B (x i)))) = ⊤) :
    IsUnramifiedAt A (PrimeSpectrum.comap (algebraMap B k) ⊥).asIdeal := by
  let pr : k ⊗[B] Ω[B⁄R] →ₗ[k] k ⊗[B] Ω[B⁄A] := (KaehlerDifferential.map R A B B).baseChange k
  have hzero : pr = 0 := LinearMap.ext_on_range hx (by simp [pr])
  have hsub : Subsingleton (k ⊗[B] Ω[B⁄A]) := not_nontrivial_iff_subsingleton.mp fun _ ↦
    LinearMap.ne_zero_of_surjective
      (LinearMap.baseChange_surjective k (KaehlerDifferential.map_surjective R A B)) hzero
  set p : PrimeSpectrum B := PrimeSpectrum.comap (algebraMap B k) ⊥
  let K := FractionRing k
  have hker : p.asIdeal ≤ RingHom.ker (algebraMap B K) := fun b hb ↦ by
    have hb0 : algebraMap B k b = 0 := hb
    simp [RingHom.mem_ker, IsScalarTower.algebraMap_apply B k K, hb0]
  let toK : p.asIdeal.ResidueField →ₐ[B] K :=
    Ideal.ResidueField.liftₐ p.asIdeal (Algebra.ofId B K) hker fun b hb ↦
      IsUnit.mk0 _ fun h0 ↦ hb <| (IsFractionRing.injective k K) <| by
        simpa [IsScalarTower.algebraMap_apply B k K] using h0
  algebraize [toK.toRingHom]
  refine unramifiedLocus_eq_compl_support.superset fun hp : p ∈ Module.support B Ω[B⁄A] ↦ ?_
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hp
  have : Nontrivial (p.asIdeal.ResidueField ⊗[B] Ω[B⁄A]) := hp
  obtain ⟨m, hm⟩ := exists_ne (0 : p.asIdeal.ResidueField ⊗[B] Ω[B⁄A])
  obtain ⟨g, hg⟩ := (Algebra.linearMap p.asIdeal.ResidueField K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap p.asIdeal.ResidueField K).injective)
  have htmul : (1 : K) ⊗ₜ[p.asIdeal.ResidueField] m ≠ 0 := fun h0 ↦ by
    have h1 := congrArg ((_root_.TensorProduct.lid p.asIdeal.ResidueField
      (p.asIdeal.ResidueField ⊗[B] Ω[B⁄A])).toLinearMap ∘ₗ
      g.rTensor (p.asIdeal.ResidueField ⊗[B] Ω[B⁄A])) h0
    have hg1 : g 1 = 1 := by simpa using LinearMap.congr_fun hg 1
    exact hm (by simpa [hg1] using h1)
  have : Nontrivial (K ⊗[p.asIdeal.ResidueField] (p.asIdeal.ResidueField ⊗[B] Ω[B⁄A])) :=
    ⟨⟨(1 : K) ⊗ₜ m, 0, htmul⟩⟩
  have hntK : Nontrivial (K ⊗[B] Ω[B⁄A]) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange B p.asIdeal.ResidueField K K
      Ω[B⁄A]).symm.nontrivial
  have : Subsingleton (K ⊗[k] (k ⊗[B] Ω[B⁄A])) := inferInstance
  have : Subsingleton (K ⊗[B] Ω[B⁄A]) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange B k K K Ω[B⁄A]).symm.toEquiv.subsingleton
  exact not_subsingleton (K ⊗[B] Ω[B⁄A]) this

end Algebra
