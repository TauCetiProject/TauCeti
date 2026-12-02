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

* `IsExponent.map_apply_of_mem_map_iwahori`: `ℓ (ρ k v) = ξ (diagGL d) • ℓ v` for `k ∈ Iw` with
  integral unit diagonal `d : m → 𝒪ˣ`.
* `IsExponent.map_apply_of_mem_map_iwahori_of_unit_diag_eq_one` and
  `IsExponent.map_smoothAverage_map_iwahori`: `Iw`-invariance and `e_{Iw}`-invariance of `ℓ` when
  `ξ` is trivial on integral unit diagonals (the unramified case).
* `IsExponent.smul_eq_self_of_diagGL_mem_map_iwahoriOne` and
  `IsExponent.smul_eq_self_of_mem_invariants_map_iwahori`: `ξ` acts trivially on `ℓ v` along
  `T ∩ I₁` (for any `v`) and along integral unit diagonals (for `v ∈ V^{Iw}`).

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.
* T. Haines, R. Kottwitz, and A. Prasad, *Iwahori–Hecke algebras*, J. Ramanujan Math. Soc. **25**
  (2010), 113–145.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/LocalGL/Iwahori/SphericalExponents.lean`
  (`New.IsExponent.eq_zero_of_eq_zero_on_spherical`).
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
`ξ (diagGL d)`: `ℓ (ρ k v) = ξ (diagGL d) • ℓ v`. -/
theorem IsExponent.map_apply_of_mem_map_iwahori (hℓ : ρ.IsExponent _ hI _ ξ ℓ) {k : GL m K}
    (hk : k ∈ (TauCeti.iwahori m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))
    {d : m → (Valued.v (R := K)).valuationSubringˣ}
    (hd : ∀ i, ((d i : (Valued.v (R := K)).valuationSubring) : K) = (k : Matrix m m K) i i)
    (v : V) :
    ℓ (ρ k v) =
      ξ ⟨TauCeti.diagGL (fun i ↦ Units.map (algebraMap _ K).toMonoidHom (d i)),
        (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr fun _ _ _ ↦ by simp⟩ • ℓ v := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  obtain ⟨g, hg, rfl⟩ := hk
  have hd_eq (i : m) : (d i : 𝒪) = (g : Matrix m m 𝒪) i i :=
    Subtype.ext (by simpa [GeneralLinearGroup.map_apply] using hd i)
  have hu_mem : (TauCeti.diagGL d)⁻¹ * g ∈ TauCeti.iwahoriOne m 𝒪 := by
    rw [TauCeti.iwahoriOne, TauCeti.mem_upperUnitriangularCongruenceSubgroup_iff]
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · rw [Units.val_mul, ← map_inv, TauCeti.diagGL_coe, Matrix.diagonal_mul]
      exact Ideal.mul_mem_left _ _ (TauCeti.mem_upperTriangularCongruenceSubgroup_iff.mp hg hji)
    · simp [← map_inv, Matrix.diagonal_mul, ← hd_eq i]
  have hfac : GeneralLinearGroup.map (algebraMap 𝒪 K) g =
      TauCeti.diagGL (fun i ↦ Units.map (algebraMap 𝒪 K).toMonoidHom (d i)) *
        GeneralLinearGroup.map (algebraMap 𝒪 K) ((TauCeti.diagGL d)⁻¹ * g) := by
    have hmap : GeneralLinearGroup.map (algebraMap 𝒪 K) (TauCeti.diagGL d) =
        TauCeti.diagGL (fun i ↦ Units.map (algebraMap 𝒪 K).toMonoidHom (d i)) := by ext i j; simp
    rw [← hmap, ← map_mul, mul_inv_cancel_left]
  rw [hfac, map_mul, mul_apply_eq_comp]
  refine (hℓ.map_apply_of_conj_mem (t := ⟨TauCeti.diagGL (fun i ↦
    Units.map (algebraMap 𝒪 K).toMonoidHom (d i)),
    (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr fun _ _ _ ↦ by simp⟩) (fun c hc ↦
    ((TauCeti.diagGL_mem_normalizer_map_iwahoriOne_iff (A := 𝒪)).mpr
      (fun _ _ ↦ by simp) c).mp hc) _).trans ?_
  rw [hℓ.map_apply_of_mem ⟨_, hu_mem, rfl⟩]

/-- If `ξ` is trivial on integral unit diagonal matrices, then any exponent `ℓ` for `ξ` at `I₁` is
invariant under the full Iwahori subgroup `Iw`: `ℓ (ρ k v) = ℓ v` for all `k ∈ Iw`. -/
theorem IsExponent.map_apply_of_mem_map_iwahori_of_unit_diag_eq_one (hℓ : ρ.IsExponent _ hI _ ξ ℓ)
    (hξ : ∀ d : m → (Valued.v (R := K)).valuationSubringˣ,
      ξ ⟨TauCeti.diagGL (fun i ↦ Units.map (algebraMap _ K).toMonoidHom (d i)),
        (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr fun _ _ _ ↦ by simp⟩ = 1)
    {k : GL m K}
    (hk : k ∈ (TauCeti.iwahori m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) (v : V) :
    ℓ (ρ k v) = ℓ v := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  obtain ⟨g, hg, rfl⟩ := hk
  have := isLocalHom_of_le_jacobson (IsLocalRing.ringJacobson_eq_maximalIdeal 𝒪).ge
  have hunit (i : m) : IsUnit ((g : Matrix m m 𝒪) i i) :=
    isUnit_of_map_unit (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪)) _ <| by
      rw [← TauCeti.UpperTriangularCongruenceSubgroup.diag_apply_val ⟨g, hg⟩]
      exact Units.isUnit _
  let d : m → 𝒪ˣ := fun i ↦ (hunit i).unit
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
      ξ ⟨TauCeti.diagGL (fun i ↦ Units.map (algebraMap _ K).toMonoidHom (d i)),
        (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr fun _ _ _ ↦ by simp⟩ = 1)
    (v : V) :
    ℓ (smoothAverage (ρ.comp ((TauCeti.iwahori m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype) hIw v) = ℓ v :=
  map_smoothAverage_of_forall_apply_eq _ hIw ℓ
    (fun k ↦ hℓ.map_apply_of_mem_map_iwahori_of_unit_diag_eq_one hξ k.property v)

/-- Every diagonal matrix `diagGL t ∈ I₁` satisfies `ξ (diagGL t) • ℓ v = ℓ v`, so a nonzero
exponent forces `ξ` to be trivial on `T ∩ I₁`. -/
theorem IsExponent.smul_eq_self_of_diagGL_mem_map_iwahoriOne (hℓ : ρ.IsExponent _ hI _ ξ ℓ)
    {t : m → Kˣ}
    (ht : TauCeti.diagGL t ∈ (TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) (v : V) :
    ξ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr fun i j _ ↦ by
      have hi := TauCeti.valuation_diag_eq_one_of_mem_map_iwahoriOne ht i
      have hj := TauCeti.valuation_diag_eq_one_of_mem_map_iwahoriOne ht j
      simp only [TauCeti.diagGL_coe, Matrix.diagonal_apply_eq] at hi hj; exact (hi.trans hj.symm).le
      ⟩ • ℓ v = ℓ v := by
  have hval (i : m) : (Valued.v (R := K)).valuationSubring.valuation (t i : K) = 1 := by
    simpa [TauCeti.diagGL_coe] using TauCeti.valuation_diag_eq_one_of_mem_map_iwahoriOne ht i
  have hact := hℓ.map_apply_of_conj_mem (t := ⟨TauCeti.diagGL t,
    (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr fun i j _ ↦
      ((hval i).trans (hval j).symm).le⟩) (fun c hc ↦
    ((TauCeti.diagGL_mem_normalizer_map_iwahoriOne_iff
      (A := (Valued.v (R := K)).valuationSubring)).mpr
      (fun i j ↦ (hval i).trans (hval j).symm) c).mp hc) v
  rw [← hact, hℓ.map_apply_of_mem ht v]

/-- On an `Iw`-invariant vector `v` (in particular any spherical vector), every integral unit
diagonal matrix `diagGL d` satisfies `ξ (diagGL d) • ℓ v = ℓ v`. -/
theorem IsExponent.smul_eq_self_of_mem_invariants_map_iwahori (hℓ : ρ.IsExponent _ hI _ ξ ℓ)
    {v : V} (hv : v ∈ invariants (ρ.comp
      ((TauCeti.iwahori m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    (d : m → (Valued.v (R := K)).valuationSubringˣ) :
    ξ ⟨TauCeti.diagGL (fun i ↦ Units.map (algebraMap _ K).toMonoidHom (d i)),
      (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr fun _ _ _ ↦ by simp⟩ • ℓ v = ℓ v := by
  have hmem : TauCeti.diagGL (fun i ↦ Units.map (algebraMap _ K).toMonoidHom (d i)) ∈
      (TauCeti.iwahori m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)) :=
    ⟨TauCeti.diagGL d,
      TauCeti.mem_upperTriangularCongruenceSubgroup_iff.mpr fun _ _ hji ↦ by simp [hji.ne'],
      by ext i j; simp⟩
  have hfix : ρ (TauCeti.diagGL (fun i ↦ Units.map (algebraMap _ K).toMonoidHom (d i))) v = v :=
    hv ⟨_, hmem⟩
  rw [← hℓ.map_apply_of_mem_map_iwahori hmem (fun i ↦ by simp) v, hfix]

end Representation
