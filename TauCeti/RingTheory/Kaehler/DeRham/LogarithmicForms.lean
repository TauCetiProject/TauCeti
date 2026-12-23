/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.PPow
public import TauCeti.RingTheory.Kaehler.DeRham.InverseCartier
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.RingTheory.Derivation.LogDeriv
import TauCeti.RingTheory.Derivation.PCurvature.RankOne
import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative

/-!
# Logarithmic forms of degree zero and one

Let `S` be an `R`-algebra of prime characteristic `p`. The logarithmic `n`-forms `ν(n)` of `S`
over `R` (`TauCeti.KaehlerDeRham.logarithmicForms`) are the closed `n`-forms `ω` whose cohomology
class is fixed by the inverse Cartier operator, `[ω] = C⁻¹ ω`. This file determines them in the
two lowest degrees.

In degree zero, `ν(0)` consists of the functions `a` with `a ^ p = a`.

In degree one, let `S = k` be a field. **Cartier's theorem** says that `ν(1)` consists of the
logarithmic differentials `u⁻¹ du` of the units `u` of `k`. The base ring `R` is arbitrary, and
`Ω[k⁄R]` is not assumed to be finite-dimensional.

The proof reads `[ω] = C⁻¹ ω` as the vanishing of a `p`-curvature. Over any `S`, a logarithmic
`1`-form `ω` satisfies `ω(δ) ^ p + δ^[p - 1] (ω(δ)) = ω(δ^[p])` for every derivation `δ`. This is
additive in `ω`, and for the representative `b ^ (p - 1) db` of `C⁻¹ (db)` it is Hochschild's
identity. It says that the connection `d - ω` on `S` has vanishing `p`-curvature. Over a field
`k`, write `ω = ∑ ωᵢ dbᵢ` in a basis of `Ω[k⁄R]` consisting of exact differentials `dbᵢ`, a finite
sum over `i ∈ s`. For `i ∈ s` the coordinate derivation `∂ᵢ` has `∂ᵢ^[p] = 0` and `∂ᵢ bᵢ = 1`, so
Katz's projector gives a unit `u` with `∂ᵢ u = ωᵢ u`. As `ω` is closed, `ωᵢ` lies in the subfield
killed by the `∂ⱼ` with `j ∉ s`, which `∂ᵢ` preserves, so `u` can be chosen there. Then
`ω - u⁻¹ du` is a logarithmic `1`-form that involves only the `dbⱼ` with `j ∈ s`, `j ≠ i`, and the
theorem follows by induction on `s`.

## Main results

* `TauCeti.KaehlerDeRham.pow_add_iterate_liftKaehlerDifferential_of_mem_logarithmicForms`:
  `ω(δ) ^ p + δ^[p - 1] (ω(δ)) = ω(δ^[p])` for a logarithmic `1`-form `ω` and a derivation `δ`.
* `TauCeti.KaehlerDeRham.mem_logarithmicForms_zero_iff`: `ν(0)` consists of the functions `a`
  with `a ^ p = a`.
* `TauCeti.KaehlerDeRham.units_inv_smul_ι_D_mem_logarithmicForms`: `u⁻¹ du` is a logarithmic
  `1`-form.
* `TauCeti.KaehlerDeRham.mem_logarithmicForms_one_iff`: over a field, `ν(1)` consists of the
  logarithmic differentials `u⁻¹ du`.

## References

* P. Cartier, *Questions de rationalité des diviseurs en géométrie algébrique*, Bull. Soc. Math.
  France **86** (1958), 177–251.
* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), 1–118, §7.1.
* S. Bloch and K. Kato, *p-adic étale cohomology*, Publ. Math. IHÉS **63** (1986), §2.
-/

public section

open KaehlerDifferential

namespace TauCeti.KaehlerDeRham

section CommRing

variable (p : ℕ) [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [CharP S p]

/-- The image of a `1`-form `ω` under the inverse Cartier operator is represented by a closed
`1`-form `θ` with `δ^[p - 1] (θ(δ)) - θ(δ^[p]) = -ω(δ) ^ p` for every derivation `δ`. -/
private theorem exists_inverseCartier_ι_eq (ω : Ω[S⁄R]) :
    ∃ (θ : Ω[S⁄R]) (hθ : ExteriorAlgebra.ι S θ ∈ (isDGAlgebra R S).cycles),
      inverseCartier p R S (ExteriorAlgebra.ι S ω) = Ideal.Quotient.mk _ ⟨_, hθ⟩ ∧
      ∀ δ : Derivation R S S, δ^[p - 1] (δ.liftKaehlerDifferential θ) -
        (δ.pPow p).liftKaehlerDifferential θ = -δ.liftKaehlerDifferential ω ^ p := by
  induction ω using KaehlerDifferential.inductionOn with
  | D b =>
    have h := LinearMap.map_smul (ExteriorAlgebra.ι S) (b ^ (p - 1)) (D R S b)
    refine ⟨b ^ (p - 1) • D R S b, h ▸ pow_smul_ι_D_mem_cycles b _, ?_, fun δ ↦ ?_⟩
    · rw [inverseCartier_ι_D]
      exact congrArg _ (Subtype.ext h.symm)
    · simpa using δ.iterate_pow_mul_sub_pow_mul_iterate p b
  | smul s ω ih =>
    obtain ⟨θ, hθ, h, hδ⟩ := ih
    have hsθ := LinearMap.map_smul (ExteriorAlgebra.ι S) (s ^ p) θ
    rw [Algebra.smul_def] at hsθ
    refine ⟨s ^ p • θ, hsθ ▸ mul_mem
      (algebraMap_pow_mem_cycles (CharP.cast_eq_zero S p) s) hθ, ?_, fun δ ↦ ?_⟩
    · rw [LinearMap.map_smul, inverseCartier_smul, inverseCartier_algebraMap, h, ← map_mul]
      exact congrArg _ (Subtype.ext hsθ.symm)
    · have hs : δ (s ^ p) = 0 :=
        δ.map_pow_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero S p) s
      simp only [LinearMap.map_smul, smul_eq_mul]
      rw [δ.iterate_apply_mul_of_apply_eq_zero hs, ← mul_sub, hδ, mul_pow, mul_neg]
  | add ω₁ ω₂ ih₁ ih₂ =>
    obtain ⟨θ₁, hθ₁, h₁, hδ₁⟩ := ih₁
    obtain ⟨θ₂, hθ₂, h₂, hδ₂⟩ := ih₂
    have h := map_add (ExteriorAlgebra.ι S) θ₁ θ₂
    refine ⟨θ₁ + θ₂, h ▸ add_mem hθ₁ hθ₂, ?_, fun δ ↦ ?_⟩
    · rw [map_add, map_add, h₁, h₂, ← map_add]
      exact congrArg _ (Subtype.ext h.symm)
    · rw [map_add, map_add, map_add, iterate_map_add, add_pow_char, neg_add, ← hδ₁, ← hδ₂]
      abel

/-- **A logarithmic `1`-form has vanishing `p`-curvature.** For a logarithmic `1`-form `ω` and a
derivation `δ` with values `ω(δ) = δ.liftKaehlerDifferential ω`,
`ω(δ) ^ p + δ^[p - 1] (ω(δ)) = ω(δ^[p])`. -/
theorem pow_add_iterate_liftKaehlerDifferential_of_mem_logarithmicForms {ω : Ω[S⁄R]}
    (hω : ExteriorAlgebra.ι S ω ∈ logarithmicForms p R S 1) (δ : Derivation R S S) :
    δ.liftKaehlerDifferential ω ^ p + δ^[p - 1] (δ.liftKaehlerDifferential ω) =
      (δ.pPow p).liftKaehlerDifferential ω := by
  obtain ⟨-, hc, he⟩ := (mem_logarithmicForms_iff p R S).mp hω
  obtain ⟨θ, hθ, h, hδ⟩ := exists_inverseCartier_ι_eq p ω
  rw [h, ← sub_eq_zero, ← map_sub, IsDGAlgebra.quotientMk_eq_zero_iff,
    IsDGAlgebra.mem_boundaries, Subalgebra.coe_sub, ← map_sub, ι_mem_range_extDeriv_iff] at he
  -- `ω = θ + df`, and `δ^[p - 1] (δ f) = δ^[p] f`.
  obtain ⟨f, hf⟩ := he
  obtain rfl : θ + D R S f = ω := by rw [hf, add_sub_cancel]
  have hexact : δ^[p - 1] (δ f) = δ.pPow p f := by
    rw [Derivation.pPow_apply, ← Function.iterate_succ_apply, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  specialize hδ δ
  simp only [map_add, iterate_map_add, Derivation.liftKaehlerDifferential_comp_D, hexact] at hδ ⊢
  linear_combination hδ

/-- **Logarithmic forms of degree zero**: `ν(0)` consists of the functions `a` with
`a ^ p = a`. -/
theorem mem_logarithmicForms_zero_iff {ω : ExteriorAlgebra S Ω[S⁄R]} :
    ω ∈ logarithmicForms p R S 0 ↔
      ∃ a : S, a ^ p = a ∧ algebraMap S (ExteriorAlgebra S Ω[S⁄R]) a = ω := by
  rw [mem_logarithmicForms_iff]
  constructor
  · rintro ⟨h0, hc, he⟩
    obtain ⟨a, rfl⟩ : ∃ a : S, algebraMap S _ a = ω :=
      ⟨_, (exteriorPower.coe_eq_algebraMap_zeroEquiv ⟨ω, h0⟩).symm⟩
    rw [inverseCartier_algebraMap, ← sub_eq_zero, ← map_sub, IsDGAlgebra.quotientMk_eq_zero_iff,
      IsDGAlgebra.mem_boundaries, Subalgebra.coe_sub, ← map_sub,
      algebraMap_mem_range_extDeriv_iff, sub_eq_zero] at he
    exact ⟨a, he.symm, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨?_, ha ▸ algebraMap_pow_mem_cycles (CharP.cast_eq_zero S p) a, ?_⟩
    · rw [ExteriorAlgebra.exteriorPower, pow_zero]
      exact Submodule.algebraMap_mem a
    · rw [inverseCartier_algebraMap]
      exact congrArg _ (Subtype.ext (congrArg (algebraMap S _) ha.symm))

/-- The logarithmic differential `u⁻¹ du` of a unit `u` is a logarithmic `1`-form. -/
theorem units_inv_smul_ι_D_mem_logarithmicForms (u : Sˣ) :
    (↑u⁻¹ : S) • ExteriorAlgebra.ι S (D R S u) ∈ logarithmicForms p R S 1 := by
  refine (mem_logarithmicForms_iff p R S).mpr
    ⟨?_, _, (inverseCartier_units_inv_smul_ι_D p R S u).symm⟩
  exact Submodule.smul_mem _ _ (ExteriorAlgebra.ι_mem_exteriorPower_one _)

end CommRing

section Field

variable (p : ℕ) [Fact p.Prime] {A k ι : Type*} [CommRing A] [Field k] [CharP k p] [Algebra A k]
  {B : Module.Basis ι k Ω[k⁄A]} {b : ι → k}

/-- Let `dbⱼ` be a basis of `Ω[k⁄A]`, let `ω = ∑ ωⱼ dbⱼ` be a logarithmic `1`-form with `ωⱼ = 0` for
`j ∉ s`, and let `i ∈ s`. Then there is a unit `u` with `∂ᵢ u = ωᵢ u` and `∂ⱼ u = 0` for `j ∉ s`. -/
private theorem exists_units_dualDerivation_eq_mul (hB : ∀ j, D A k (b j) = B j)
    {s : Set ι} {ω : Ω[k⁄A]} (hω : ExteriorAlgebra.ι k ω ∈ logarithmicForms p A k 1)
    (hs : ∀ j ∉ s, B.repr ω j = 0) {i : ι} (hi : i ∈ s) :
    ∃ u : kˣ, (∀ j ∉ s, B.dualDerivation j u = 0) ∧
      B.dualDerivation i u = B.repr ω i * u := by
  classical
  set δ := B.dualDerivation i
  set a := B.repr ω i with ha
  have hcurv : (-a) ^ p + δ^[p - 1] (-a) = 0 := by
    have h := pow_add_iterate_liftKaehlerDifferential_of_mem_logarithmicForms p hω δ
    rw [Derivation.pPow_dualDerivation_eq_zero hB p i, Derivation.liftKaehlerDifferential_zero,
      LinearMap.zero_apply, B.liftKaehlerDifferential_dualDerivation, B.coord_apply] at h
    rw [neg_pow, neg_one_pow_char, iterate_map_neg δ]
    linear_combination -h
  -- The subfield `L` killed by the `∂ⱼ` for `j ∉ s` is stable under `δ` and contains `a` and `bᵢ`.
  let L : Subfield k :=
    { carrier := {x | ∀ j ∉ s, B.dualDerivation j x = 0}
      zero_mem' := fun j _ ↦ map_zero _
      one_mem' := fun j _ ↦ Derivation.map_one_eq_zero _
      add_mem' := fun hx hy j hj ↦ by rw [map_add, hx j hj, hy j hj, add_zero]
      mul_mem' := fun hx hy j hj ↦ by
        rw [Derivation.leibniz, hx j hj, hy j hj, smul_zero, smul_zero, add_zero]
      neg_mem' := fun hx j hj ↦ by rw [map_neg, hx j hj, neg_zero]
      inv_mem' := fun x hx j hj ↦ by rw [Derivation.leibniz_inv, hx j hj, smul_zero] }
  have hδL (x : k) (hx : x ∈ L) : δ x ∈ L := fun j hj ↦ by
    have h := congr($(B.lie_dualDerivation_eq_zero hB j i) x)
    rwa [Derivation.commutator_apply, hx j hj, map_zero, sub_zero, zero_apply] at h
  have hbL : b i ∈ L := fun j hj ↦ by
    rw [B.dualDerivation_apply_of_kaehlerD_eq hB, ite_eq_right (ne_of_mem_of_not_mem hi hj)]
  obtain ⟨-, hc, -⟩ := (mem_logarithmicForms_iff p A k).mp hω
  have haL : a ∈ L := fun j hj ↦ by
    rw [ha, B.dualDerivation_repr_comm hB ((IsDGAlgebra.mem_cycles _).mp hc), hs j hj, map_zero]
  -- `L.toSubring` and `L` have the same underlying ring, and `L` is a field.
  have : IsLocalRing L.toSubring := inferInstanceAs (IsLocalRing L)
  obtain ⟨u, huL, hu⟩ := δ.exists_unit_mem_horizontal p L.toSubring hδL hbL
    (by rw [B.dualDerivation_apply_of_kaehlerD_eq hB, ite_eq_left rfl]) (neg_mem haL) hcurv
  exact ⟨u, huL, by linear_combination hu⟩

/-- Let `dbⱼ` be a basis of `Ω[k⁄A]`. A logarithmic `1`-form involving only the differentials `dbⱼ`
for `j` in a finite set `s` is a logarithmic differential. -/
private theorem exists_logDeriv_eq_of_support_subset (hB : ∀ j, D A k (b j) = B j)
    (s : Finset ι) {ω : Ω[k⁄A]} (hω : ExteriorAlgebra.ι k ω ∈ logarithmicForms p A k 1)
    (hs : ∀ j ∉ s, B.repr ω j = 0) : ∃ u : kˣ, (D A k).logDeriv (.ofMul u) = ω := by
  classical
  induction s using Finset.induction_on generalizing ω with
  | empty =>
    refine ⟨1, ?_⟩
    rw [ofMul_one, map_zero, eq_comm, ← B.repr.map_eq_zero_iff]
    exact Finsupp.ext fun j ↦ hs j (Finset.notMem_empty j)
  | insert i s hi ih =>
    obtain ⟨u, huL, hu⟩ := exists_units_dualDerivation_eq_mul p hB (s := insert i s) hω
      (fun j hj ↦ hs j (by simpa using hj)) (Set.mem_insert i s)
    -- Subtracting `u⁻¹ du` removes `dbᵢ` and introduces no new differential.
    obtain ⟨v, hv⟩ := ih (ω := ω - (D A k).logDeriv (.ofMul u)) (by
      rw [map_sub, Derivation.logDeriv_apply, LinearMap.map_smul]
      exact sub_mem hω (units_inv_smul_ι_D_mem_logarithmicForms p u)) fun j hj ↦ by
        rw [map_sub, sub_apply, Derivation.logDeriv_apply, LinearEquiv.map_smul,
          smul_apply, smul_eq_mul, ← Module.Basis.dualDerivation_apply]
        rcases eq_or_ne j i with rfl | hji
        · rw [hu, mul_left_comm, u.inv_mul, mul_one, sub_self]
        · rw [huL j (by simp [hji, hj]), hs j (by simp [hji, hj]), mul_zero, sub_zero]
    exact ⟨u * v, by rw [ofMul_mul, map_add, hv, add_sub_cancel]⟩

/-- **Cartier's theorem on logarithmic differentials.** Let `k` be a field of characteristic `p`
over any base ring `A`. The logarithmic `1`-forms, the closed `1`-forms whose cohomology class is
fixed by the inverse Cartier operator, are exactly the logarithmic differentials `u⁻¹ du` of the
units `u` of `k`. -/
theorem mem_logarithmicForms_one_iff {ω : ExteriorAlgebra k Ω[k⁄A]} :
    ω ∈ logarithmicForms p A k 1 ↔
      ∃ u : kˣ, (↑u⁻¹ : k) • ExteriorAlgebra.ι k (D A k u) = ω := by
  refine ⟨fun hω ↦ ?_, ?_⟩
  · obtain ⟨η, rfl⟩ : ∃ η : Ω[k⁄A], ExteriorAlgebra.ι k η = ω :=
      ⟨_, exteriorPower.ι_oneEquiv ⟨ω, ((mem_logarithmicForms_iff p A k).mp hω).1⟩⟩
    obtain ⟨_, B, b, hB⟩ := KaehlerDifferential.exists_basis_D A k
    obtain ⟨u, hu⟩ := exists_logDeriv_eq_of_support_subset p hB (B.repr η).support hω
      fun j ↦ Finsupp.notMem_support_iff.mp
    exact ⟨u, by rw [← hu, Derivation.logDeriv_apply, LinearMap.map_smul]⟩
  · rintro ⟨u, rfl⟩
    exact units_inv_smul_ι_D_mem_logarithmicForms p u

end Field

end TauCeti.KaehlerDeRham
