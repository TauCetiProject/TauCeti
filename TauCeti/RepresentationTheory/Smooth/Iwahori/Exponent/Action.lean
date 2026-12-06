/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Dominant
public import TauCeti.RepresentationTheory.Smooth.Exponent
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori

/-!
# Action of the full Iwahori subgroup on pro-`p` Iwahori exponents

Let `K` be a valued field with valuation subring `𝒪`, `m` a finite linear order, and
`I₁ ⊆ Iw ⊆ GL_m(K)` the images of `TauCeti.iwahoriOne m 𝒪` and `TauCeti.iwahori m 𝒪`. For a smooth
`R`-linear representation `ρ` of `GL_m(K)` with `I₁` compact of invertible pro-order over `R` and an
exponent `ℓ : V →ₗ[R] W` at `I₁` for a character `ξ` of `T⁺ = 𝒪.valuation.dominantDiagSubmonoid m`,
factoring any `k ∈ Iw` into its integral unit diagonal and an element of `I₁` yields the action of
`Iw` on `ℓ`:

* `IsExponent.map_apply_of_mem_map_iwahori`: `ℓ (ρ k v) = ξ (𝒪.unitDiag d) • ℓ v` for `k ∈ Iw` with
  integral unit diagonal `d : m → 𝒪ˣ`.
* `IsExponent.map_apply_of_mem_map_iwahori_of_unit_diag_eq_one` and
  `IsExponent.map_smoothAverage_map_iwahori`: `Iw`-invariance and `e_{Iw}`-invariance of `ℓ` when
  `ξ` is trivial on integral unit diagonals (the unramified case).
* `IsExponent.smul_eq_self_of_diagGL_mem_map_iwahoriOne` and
  `IsExponent.smul_eq_self_of_mem_invariants_map_iwahori`: `ξ` acts trivially on `ℓ v` along
  `T ∩ I₁` (for any `v`) and along integral unit diagonals (for `v ∈ V^{Iw}`).
* `IsExponent.map_apply_diagGL_of_valuation_eq`: `ℓ (ρ (diagGL t) v) = ξ (diagGL t) • ℓ v` on all
  `v` whenever all entries `t i` have the same valuation.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.
* T. Haines, R. Kottwitz, and A. Prasad, *Iwahori–Hecke algebras*, J. Ramanujan Math. Soc. **25**
  (2010), 113–145.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  `src/Lib/LocalGL/Iwahori/SphericalExponents.lean`
  (`New.IsExponent.eq_zero_of_eq_zero_on_spherical`) and
  `src/Lib/LocalGL/Iwahori/QuadraticRelation.lean` (`New.IsExponent.apply_diagGL_unit`).
-/

public section

open Matrix

namespace Representation

variable {R K Γ₀ V W : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {m : Type*} [Fintype m] [LinearOrder m] {ρ : Representation R (GL m K) V} [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  {hI : TauCeti.HasUnitProOrder R
    ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))}
  {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R} {ℓ : V →ₗ[R] W}

/-- Every `k ∈ Iw` with integral unit diagonal `d : m → 𝒪ˣ` acts on an exponent `ℓ` at `I₁` by
`ξ (𝒪.unitDiag d)`: `ℓ (ρ k v) = ξ (𝒪.unitDiag d) • ℓ v`. -/
theorem IsExponent.map_apply_of_mem_map_iwahori (hℓ : ρ.IsExponent _ hI _ ξ ℓ) {k : GL m K}
    (hk : k ∈ (TauCeti.iwahori m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))
    {d : m → (Valued.v (R := K)).valuationSubringˣ}
    (hd : ∀ i, ((d i : (Valued.v (R := K)).valuationSubring) : K) = (k : Matrix m m K) i i)
    (v : V) :
    ℓ (ρ k v) = ξ ((Valued.v (R := K)).valuationSubring.unitDiag d) • ℓ v := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  obtain ⟨g, hg, rfl⟩ := hk
  have hd_eq (i : m) : (d i : 𝒪) = (g : Matrix m m 𝒪) i i :=
    Subtype.ext (by simpa [GeneralLinearGroup.map_apply] using hd i)
  have hu_mem : (TauCeti.diagGL d)⁻¹ * g ∈ TauCeti.iwahoriOne m 𝒪 :=
    (TauCeti.inv_diagGL_mul_mem_upperUnitriangularCongruenceSubgroup_iff hg).mpr fun i ↦ by
      simp [hd_eq i]
  have hfac : GeneralLinearGroup.map (algebraMap 𝒪 K) g =
      (𝒪.unitDiag d : GL m K) *
        GeneralLinearGroup.map (algebraMap 𝒪 K) ((TauCeti.diagGL d)⁻¹ * g) := by
    rw [ValuationSubring.unitDiag_coe, ← TauCeti.map_diagGL (algebraMap 𝒪 K) d, ← map_mul,
      mul_inv_cancel_left]
  rw [hfac, map_mul, mul_apply_eq_comp]
  refine (hℓ.map_apply_of_conj_mem (t := 𝒪.unitDiag d) (fun c hc ↦ by
    rw [ValuationSubring.unitDiag_coe]
    exact ((TauCeti.diagGL_mem_normalizer_map_iwahoriOne_iff (A := 𝒪)).mpr
      (fun _ _ ↦ by simp) c).mp hc) _).trans ?_
  rw [hℓ.map_apply_of_mem ⟨_, hu_mem, rfl⟩]

/-- If `ξ` is trivial on integral unit diagonal matrices, then any exponent `ℓ` for `ξ` at `I₁` is
invariant under the full Iwahori subgroup `Iw`: `ℓ (ρ k v) = ℓ v` for all `k ∈ Iw`. -/
theorem IsExponent.map_apply_of_mem_map_iwahori_of_unit_diag_eq_one (hℓ : ρ.IsExponent _ hI _ ξ ℓ)
    (hξ : ∀ d : m → (Valued.v (R := K)).valuationSubringˣ,
      ξ ((Valued.v (R := K)).valuationSubring.unitDiag d) = 1)
    {k : GL m K}
    (hk : k ∈ (TauCeti.iwahori m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) (v : V) :
    ℓ (ρ k v) = ℓ v := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  obtain ⟨g, hg, rfl⟩ := hk
  let d : m → 𝒪ˣ := fun i ↦
    (TauCeti.isUnit_diag_of_mem_upperTriangularCongruenceSubgroup
      (IsLocalRing.ringJacobson_eq_maximalIdeal 𝒪).ge hg i).unit
  rw [hℓ.map_apply_of_mem_map_iwahori ⟨g, hg, rfl⟩ (d := d)
    (fun i ↦ by simp [d, GeneralLinearGroup.map_apply]) v, hξ d, one_smul]

/-- If `ξ` is trivial on integral unit diagonal matrices and `Iw` is compact of invertible
pro-order over `R`, then `ℓ` is invariant under averaging over `Iw`: `ℓ (e_{Iw} v) = ℓ v`. -/
theorem IsExponent.map_smoothAverage_map_iwahori (hℓ : ρ.IsExponent _ hI _ ξ ℓ)
    [CompactSpace ((TauCeti.iwahori m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hIw : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahori m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    (hξ : ∀ d : m → (Valued.v (R := K)).valuationSubringˣ,
      ξ ((Valued.v (R := K)).valuationSubring.unitDiag d) = 1)
    (v : V) :
    ℓ (smoothAverage (ρ.comp ((TauCeti.iwahori m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype) hIw v) = ℓ v :=
  map_smoothAverage_of_forall_apply_eq _ hIw ℓ
    (fun k ↦ hℓ.map_apply_of_mem_map_iwahori_of_unit_diag_eq_one hξ k.property v)

/-- Every diagonal matrix `diagGL t ∈ I₁` satisfies `ξ (diagGL t) • ℓ v = ℓ v`; when `W` has no
`R`-torsion (e.g. `NoZeroSMulDivisors R W`), a nonzero exponent forces `ξ` to be trivial on
`T ∩ I₁`. -/
theorem IsExponent.smul_eq_self_of_diagGL_mem_map_iwahoriOne (hℓ : ρ.IsExponent _ hI _ ξ ℓ)
    {t : m → Kˣ}
    (ht : TauCeti.diagGL t ∈ (TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) (v : V) :
    ξ ⟨TauCeti.diagGL t, TauCeti.diagGL_mem_dominantDiagSubmonoid_of_mem_map_iwahoriOne ht⟩ • ℓ v =
      ℓ v := by
  have hval := TauCeti.valuation_eq_one_of_diagGL_mem_map_iwahoriOne ht
  have hact := hℓ.map_apply_of_conj_mem
    (t := ⟨TauCeti.diagGL t, TauCeti.diagGL_mem_dominantDiagSubmonoid_of_mem_map_iwahoriOne ht⟩)
    (fun c hc ↦ ((TauCeti.diagGL_mem_normalizer_map_iwahoriOne_iff
      (A := (Valued.v (R := K)).valuationSubring)).mpr
      (fun i j ↦ (hval i).trans (hval j).symm) c).mp hc) v
  rw [← hact, hℓ.map_apply_of_mem ht v]

/-- On an `Iw`-invariant vector `v` (in particular any spherical vector), every integral unit
diagonal matrix `diagGL d` satisfies `ξ (𝒪.unitDiag d) • ℓ v = ℓ v`. -/
theorem IsExponent.smul_eq_self_of_mem_invariants_map_iwahori (hℓ : ρ.IsExponent _ hI _ ξ ℓ)
    {v : V} (hv : v ∈ invariants (ρ.comp
      ((TauCeti.iwahori m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    (d : m → (Valued.v (R := K)).valuationSubringˣ) :
    ξ ((Valued.v (R := K)).valuationSubring.unitDiag d) • ℓ v = ℓ v := by
  have hmem : ((Valued.v (R := K)).valuationSubring.unitDiag d : GL m K) ∈
      (TauCeti.iwahori m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)) :=
    ⟨TauCeti.diagGL d, TauCeti.diagGL_mem_upperTriangularCongruenceSubgroup d,
      by rw [ValuationSubring.unitDiag_coe, TauCeti.map_diagGL]⟩
  rw [← hℓ.map_apply_of_mem_map_iwahori hmem (fun i ↦ by simp) v]
  exact congrArg ℓ (hv ⟨_, hmem⟩)

/-- A pro-`p` Iwahori exponent `ℓ` satisfies `ℓ (ρ (diagGL t) v) = ξ t • ℓ v` on every vector `v`
whenever all entries `t i` have the same valuation. -/
theorem IsExponent.map_apply_diagGL_of_valuation_eq (hℓ : ρ.IsExponent _ hI _ ξ ℓ)
    {t : m → Kˣ} (ht : ∀ i j : m, Valued.v (t i : K) = Valued.v (t j : K)) (v : V) :
    ℓ (ρ (TauCeti.diagGL t) v) =
      ξ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr fun i j _ ↦
        (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).le_iff_le.mp
          (ht i j).le⟩ • ℓ v := by
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  refine hℓ.map_apply_of_conj_mem (t := ⟨TauCeti.diagGL t, _⟩) (fun c hc ↦ ?_) v
  have hnorm := TauCeti.diagGL_mem_normalizer_map_iwahoriOne_iff.mpr fun i j ↦
    le_antisymm (heq.le_iff_le.mp (ht i j).le) (heq.le_iff_le.mp (ht j i).le)
  exact (Subgroup.mem_normalizer_iff.mp hnorm c).mp hc

end Representation
