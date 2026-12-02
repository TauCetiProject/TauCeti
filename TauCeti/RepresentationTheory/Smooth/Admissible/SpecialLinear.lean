/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.RepresentationTheory.Smooth.Admissible
import Mathlib.GroupTheory.NoncommCoprod
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Open
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Scalar

/-!
# Restricting admissible representations from `GL n` to `SL n`

Let `K` be a nonarchimedean local field and `n` a finite index type whose cardinality is nonzero in
`K`, for instance `Fin 2` when `K` has characteristic zero. An admissible representation `ρ` of
`GL n K` on which the scalar matrices near `1` act trivially, in particular one with a central
character over a field, restricts to an admissible representation of `SL n K`.

The restriction of `ρ` along `SL n K → GL n K` is smooth because the inclusion is continuous; the
point is the finiteness of `V^J` for a compact open subgroup `J` of `SL n K`, which is not the
trace of a compact open subgroup of `GL n K`. Take a compact open subgroup `Z = U(K, i)` of `Kˣ`
whose scalar matrices act trivially. Since the `n`-th power map of `Kˣ` is open at `1`
(`TauCeti.nhds_one_le_map_pow`), the products `scalar n z * s` with `z ∈ Z` and `s ∈ J` form a
neighbourhood of `1` in `GL n K`
(`Matrix.GeneralLinearGroup.image_scalar_mul_image_toGL_mem_nhds_one`). As the scalars are central
these products form a subgroup `Z · J`, which is therefore open, and it is compact as the image of
`Z × J`. Every element of `Z · J` acts as an element of `J`, so `V^J = V^{Z · J}` is finitely
generated (`Representation.IsAdmissible.comp_of_image_subset`).

The hypothesis on `n` cannot be dropped. Over `K = 𝔽_p((t))` with `n = p`, the group
`Q = Kˣ ⧸ (Kˣ)ᵖ` is infinite and compact, and `GL p K` acts on the locally constant functions on `Q`
through translation by the determinant. That representation is admissible with trivial central
character, but `SL p K` acts trivially on its infinite-dimensional space.

## Main results

* `Representation.IsAdmissible.comp_toGL`: over a noetherian ring, if the scalar matrices near `1`
  act trivially, the restriction of an admissible representation of `GL n K` to `SL n K` is
  admissible.
* `Representation.IsAdmissible.comp_toGL_of_forall_scalar_eq_smul`: over a field, the same for an
  admissible representation on which every scalar matrix acts by a scalar, that is, one with a
  central character.

## References

* P. Colmez, G. Dospinescu, W. Nizioł, *Factorisation de la cohomologie étale p-adique de la tour
  de Drinfeld*, Forum Math. Pi 11 (2023), e16, the restriction step in the proofs of
  Corollary 3.13 and Theorem 4.22.
-/

public section

open Filter Topology Matrix

namespace Representation

variable {K V : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [AddCommGroup V] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Admissibility on `SL n`.** Over a noetherian ring, let `ρ` be an admissible representation of
`GL n K`, for a nonarchimedean local field `K` in which `Fintype.card n` is nonzero, on which the
scalar matrices near `1` act trivially. Then its restriction to `SL n K` is admissible. -/
theorem IsAdmissible.comp_toGL {A : Type*} [CommRing A] [IsNoetherianRing A] [Module A V]
    (ρ : Representation A (GL n K) V) [IsAdmissible ρ] (hn : (Fintype.card n : K) ≠ 0)
    (hρ : ∀ᶠ z in 𝓝 (1 : Kˣ), ρ (GeneralLinearGroup.scalar n z) = 1) :
    IsAdmissible (ρ.comp (SpecialLinearGroup.toGL : SpecialLinearGroup n K →* GL n K)) := by
  refine IsAdmissible.comp_of_image_subset SpecialLinearGroup.continuous_toGL fun J hJ ↦ ?_
  -- A compact open subgroup `Z = U(K, i)` of units whose scalar matrices act trivially.
  obtain ⟨i, -, hi⟩ := TauCeti.hasBasis_nhds_one_unitFiltration.mem_iff.1 hρ
  -- The subgroup `Z · J` of `GL n K`, the image of `Z × J` under `(z, s) ↦ scalar n z * s`.
  let φ : Kˣ × SpecialLinearGroup n K →* GL n K :=
    MonoidHom.noncommCoprod (GeneralLinearGroup.scalar n) SpecialLinearGroup.toGL
      fun z _ ↦ GeneralLinearGroup.scalar_commute z _
  let U : Subgroup (GL n K) := ((TauCeti.unitFiltration K i).prod (J : Subgroup _)).map φ
  have hφp (p : Kˣ × SpecialLinearGroup n K) :
      φ p = GeneralLinearGroup.scalar n p.1 * SpecialLinearGroup.toGL p.2 :=
    MonoidHom.noncommCoprod_apply _ _ _ p
  have hφ : Continuous φ :=
    ((GeneralLinearGroup.continuous_scalar.comp continuous_fst).mul
      (SpecialLinearGroup.continuous_toGL.comp continuous_snd)).congr fun p ↦ (hφp p).symm
  have hU : IsOpen (U : Set (GL n K)) := by
    refine U.isOpen_of_mem_nhds (mem_of_superset
      (GeneralLinearGroup.image_scalar_mul_image_toGL_mem_nhds_one
        (TauCeti.nhds_one_le_map_pow hn) (TauCeti.unitFiltration_mem_nhds_one i)
        J.mem_nhds_one) ?_)
    rintro _ ⟨_, ⟨z, hz, rfl⟩, _, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨(z, s), ⟨hz, hs⟩, rfl⟩
  refine ⟨⟨U, hU⟩, ?_, ?_⟩
  · have hUc : IsCompact (U : Set (GL n K)) := by
      rw [Subgroup.coe_map, Subgroup.coe_prod]
      exact ((TauCeti.isCompact_unitFiltration i).prod hJ).image hφ
    exact hUc
  · rintro _ ⟨_, ⟨⟨z, s⟩, ⟨hz, hs⟩, rfl⟩, rfl⟩
    refine ⟨s, hs, ?_⟩
    rw [MonoidHom.comp_apply, hφp, map_mul, (hi hz : ρ (GeneralLinearGroup.scalar n z) = 1),
      one_mul]

/-- **Admissibility on `SL n` with a central character.** Over a field `k`, let `ρ` be an
admissible representation of `GL n K`, for a nonarchimedean local field `K` in which
`Fintype.card n` is nonzero, on which each scalar matrix `scalar n z` acts by a scalar `χ z`. Then
its restriction to `SL n K` is admissible. -/
theorem IsAdmissible.comp_toGL_of_forall_scalar_eq_smul {k : Type*} [Field k] [Module k V]
    (ρ : Representation k (GL n K) V) [IsAdmissible ρ] (hn : (Fintype.card n : K) ≠ 0)
    (χ : Kˣ → k) (hχ : ∀ z, ρ (GeneralLinearGroup.scalar n z) = χ z • 1) :
    IsAdmissible (ρ.comp (SpecialLinearGroup.toGL : SpecialLinearGroup n K →* GL n K)) := by
  refine IsAdmissible.comp_toGL ρ hn ?_
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact Eventually.of_forall fun _ ↦ Subsingleton.elim _ _
  -- The scalars near `1` fix a nonzero vector `v`, by smoothness, so `χ` is `1` near `1`.
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hstab : GeneralLinearGroup.scalar n ⁻¹' (ρ.stabilizer v : Set (GL n K)) ∈ 𝓝 1 :=
    (GeneralLinearGroup.continuous_scalar.isOpen_preimage _
      (IsSmooth.isOpen_stabilizer v)).mem_nhds (by simp)
  filter_upwards [hstab] with z hz
  have hzv : χ z • v = v := by simpa [hχ] using hz
  have hχz : χ z = 1 := by
    rw [← sub_eq_zero]
    exact (smul_eq_zero.1 (by rw [sub_smul, one_smul, hzv, sub_self])).resolve_right hv
  rw [hχ, hχz, one_smul]

end Representation
