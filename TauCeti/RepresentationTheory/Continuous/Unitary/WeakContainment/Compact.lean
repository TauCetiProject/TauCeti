/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Unitary.WeakContainment.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.RepresentationTheory.Compact.Intertwiner.Basic
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Basic

/-!
# Weak containment for compact groups

For a compact group weak containment detects containment. If a strongly continuous representation
`σ` on a nonzero space is weakly contained in a family of strongly continuous unitary
representations on Hilbert spaces, then there is a nonzero bounded intertwining map from `σ` to a
member of the family. Hence a topologically irreducible unitary representation is weakly contained
in the family exactly when it has a nonzero intertwining map to a member, and over `ℂ` exactly when
it is unitarily equivalent to a closed subrepresentation of a member. Weak containment in a single
representation `τ` is the case of a family with one member.

Compactness is needed: the trivial representation of `ℤ` is weakly contained in the regular
representation, which has no nonzero invariant vector.

## Main declarations

* `ContRepresentation.WeaklyContainedInFamily.exists_ne_zero` and
  `ContRepresentation.WeaklyContainedIn.exists_ne_zero`: weak containment of a nonzero
  representation gives a nonzero intertwining map.
* `ContRepresentation.IsTopologicallyIrreducible.weaklyContainedInFamily_iff_exists_ne_zero` and
  `ContRepresentation.IsTopologicallyIrreducible.weaklyContainedIn_iff_exists_ne_zero`: for a
  topologically irreducible unitary representation the converse holds as well.
* `ContRepresentation.IsTopologicallyIrreducible.weaklyContainedIn_iff_exists_subrepresentation`:
  over `ℂ`, a topologically irreducible unitary representation is weakly contained in `τ` exactly
  when it is unitarily equivalent to a closed subrepresentation of `τ`. The version for families is
  `IsTopologicallyIrreducible.weaklyContainedInFamily_iff_exists_subrepresentation`.

## References

* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Proposition F.1.8.
-/

public section

open MeasureTheory TauCeti
open scoped InnerProductSpace ComplexConjugate

namespace ContRepresentation

variable {𝕜 G ι V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedAddCommGroup W]
  [InnerProductSpace 𝕜 W] [CompleteSpace W]
  {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
  [∀ i, CompleteSpace (H i)]
  {σ : ContRepresentation 𝕜 G V} {τ : ContRepresentation 𝕜 G W}
  {π : ∀ i, ContRepresentation 𝕜 G (H i)}

/-- If there are no nonzero intertwining maps from `σ` to the members of a family of unitary
representations, then the coefficients of `σ` are orthogonal to the finite sums of coefficients of
the family. -/
private theorem integral_inner_mul_conj_eq_zero [MeasurableSpace G] [BorelSpace G]
    (hσ : ∀ v, Continuous fun g ↦ σ g v) (hπu : ∀ i, (π i).IsUnitary)
    (hπ : ∀ i (w : H i), Continuous fun g ↦ π i g w)
    (h : ∀ i, ∀ T : ContIntertwiningMap σ (π i), T = 0) (v : V) {ψ : G → 𝕜}
    (hψ : ψ ∈ diagonalCoeffSums π) :
    ∫ g, ⟪v, σ g v⟫_𝕜 * conj (ψ g) ∂haarProb G = 0 := by
  obtain ⟨n, w, hw⟩ := mem_diagonalCoeffSums_iff.1 hψ
  obtain rfl : ψ = fun g ↦ ∑ j, ⟪(w j).2, π (w j).1 g (w j).2⟫_𝕜 := funext hw
  have hterm (i : ι) (u : H i) : ∫ g, ⟪v, σ g v⟫_𝕜 * conj ⟪u, π i g u⟫_𝕜 ∂haarProb G = 0 := by
    simpa [(hπu i).inner_map_right] using
      integral_mul_eq_zero_of_forall_intertwiner_eq_zero σ hσ (π i) (hπ i)
        (fun T ↦ by rw [h i T, ContIntertwiningMap.toContinuousLinearMap_zero])
        (innerSL 𝕜 v) (innerSL 𝕜 u) u v
  have hint (j : Fin n) :
      Integrable (fun g ↦ ⟪v, σ g v⟫_𝕜 * conj ⟪(w j).2, π (w j).1 g (w j).2⟫_𝕜) (haarProb G) :=
    ((continuous_const.inner (hσ v)).mul (RCLike.continuous_conj.comp
      (continuous_const.inner (hπ _ _)))).integrable_of_compactSpace
  simp only [map_sum, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ ↦ hint j]
  exact Finset.sum_eq_zero fun j _ ↦ hterm _ _

/-- **Weak containment over a compact group gives intertwining maps.** If a strongly continuous
representation `σ` of a compact group on a nonzero space is weakly contained in a family of strongly
continuous unitary representations on Hilbert spaces, then there is a nonzero bounded intertwining
map from `σ` to a member of the family. -/
theorem WeaklyContainedInFamily.exists_ne_zero [Nontrivial V] (h : σ.WeaklyContainedInFamily π)
    (hσ : ∀ v, Continuous fun g ↦ σ g v) (hπu : ∀ i, (π i).IsUnitary)
    (hπ : ∀ i (w : H i), Continuous fun g ↦ π i g w) :
    ∃ i, ∃ T : ContIntertwiningMap σ (π i), T ≠ 0 := by
  -- if every intertwining map vanishes, a nonzero coefficient of `σ` is orthogonal in `L²` to the
  -- sums of coefficients of the family that approximate it uniformly
  by_contra! hT
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  set φ : G → 𝕜 := fun g ↦ ⟪v, σ g v⟫_𝕜 with hφ_def
  have hφ : Continuous φ := continuous_const.inner (hσ v)
  -- the `L²` norm of `φ` is positive, since `φ` is continuous and `φ 1 = ‖v‖ ^ 2`
  have hpos : 0 < ∫ g, ‖φ g‖ ^ 2 ∂haarProb G :=
    (hφ.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun g ↦ by positivity)
      (x := 1) (by simp [hφ_def, hv])
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 (Set.mem_univ 1))
  -- approximate `φ` uniformly by a sum `ψ` of coefficients of the family; it is orthogonal to `φ`
  set I := ∫ g, ‖φ g‖ ^ 2 ∂haarProb G
  obtain ⟨ψ, hψ, hφψ⟩ := weaklyContainedInFamily_def.1 h v Set.univ isCompact_univ (I / (C + 1))
    (by positivity)
  have hψc : Continuous ψ := continuous_of_mem_diagonalCoeffSums hπ hψ
  have hψ0 := integral_inner_mul_conj_eq_zero hσ hπu hπ hT v hψ
  have hφφ : Integrable (fun g ↦ φ g * conj (φ g)) (haarProb G) :=
    (hφ.mul (RCLike.continuous_conj.comp hφ)).integrable_of_compactSpace
  have hφψ' : Integrable (fun g ↦ φ g * conj (ψ g)) (haarProb G) :=
    (hφ.mul (RCLike.continuous_conj.comp hψc)).integrable_of_compactSpace
  have hI : (I : 𝕜) = ∫ g, φ g * conj (φ g - ψ g) ∂haarProb G := by
    simp only [map_sub, mul_sub]
    rw [integral_sub hφφ hφψ', hψ0, sub_zero, ← integral_ofReal]
    simp only [RCLike.mul_conj, RCLike.ofReal_pow]
  have hle : I ≤ C * (I / (C + 1)) := by
    calc I = ‖(I : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_pos hpos]
      _ ≤ C * (I / (C + 1)) * (haarProb G).real Set.univ := by
        rw [hI]
        refine norm_integral_le_of_norm_le_const (.of_forall fun g ↦ ?_)
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (hC g (Set.mem_univ g)) (hφψ g (Set.mem_univ g)).le (norm_nonneg _) hC0
      _ = C * (I / (C + 1)) := by simp
  rw [mul_div_assoc', le_div_iff₀ (by positivity)] at hle
  linarith

/-- **Weak containment over a compact group gives intertwining maps**, for a single representation:
if a strongly continuous representation `σ` of a compact group on a nonzero space is weakly
contained in a strongly continuous unitary representation `τ` on a Hilbert space, then there is a
nonzero bounded intertwining map from `σ` to `τ`. -/
theorem WeaklyContainedIn.exists_ne_zero [Nontrivial V] (h : σ.WeaklyContainedIn τ)
    (hσ : ∀ v, Continuous fun g ↦ σ g v) (hτu : τ.IsUnitary)
    (hτ : ∀ w, Continuous fun g ↦ τ g w) : ∃ T : ContIntertwiningMap σ τ, T ≠ 0 :=
  let ⟨_, hT⟩ := (weaklyContainedIn_iff_family.1 h).exists_ne_zero hσ (fun _ ↦ hτu) fun _ ↦ hτ
  hT

/-- **Weak containment of an irreducible representation of a compact group in a family.** A
topologically irreducible unitary representation of a compact group is weakly contained in a family
of strongly continuous unitary representations, all on Hilbert spaces, exactly when it has a nonzero
bounded intertwining map to a member of the family. -/
theorem IsTopologicallyIrreducible.weaklyContainedInFamily_iff_exists_ne_zero [CompleteSpace V]
    (hirr : σ.IsTopologicallyIrreducible) (hσu : σ.IsUnitary) (hπu : ∀ i, (π i).IsUnitary)
    (hπ : ∀ i (w : H i), Continuous fun g ↦ π i g w) :
    σ.WeaklyContainedInFamily π ↔ ∃ i, ∃ T : ContIntertwiningMap σ (π i), T ≠ 0 :=
  have := hirr.nontrivial
  ⟨fun h ↦ h.exists_ne_zero (h.continuous_apply hσu hπ) hπu hπ,
    fun ⟨i, _, hT⟩ ↦ (hirr.weaklyContainedIn_of_ne_zero hσu (hπu i) hT).weaklyContainedInFamily⟩

/-- **Weak containment of an irreducible representation of a compact group.** A topologically
irreducible unitary representation of a compact group is weakly contained in a strongly continuous
unitary representation `τ`, both on Hilbert spaces, exactly when it has a nonzero bounded
intertwining map to `τ`. -/
theorem IsTopologicallyIrreducible.weaklyContainedIn_iff_exists_ne_zero [CompleteSpace V]
    (hirr : σ.IsTopologicallyIrreducible) (hσu : σ.IsUnitary) (hτu : τ.IsUnitary)
    (hτ : ∀ w, Continuous fun g ↦ τ g w) :
    σ.WeaklyContainedIn τ ↔ ∃ T : ContIntertwiningMap σ τ, T ≠ 0 := by
  rw [weaklyContainedIn_iff_family,
    hirr.weaklyContainedInFamily_iff_exists_ne_zero hσu (fun _ ↦ hτu) fun _ ↦ hτ, exists_const]

/-- **Weak containment in a family is containment in a member for irreducible representations of a
compact group.** A topologically irreducible unitary representation of a compact group on a complex
Hilbert space is weakly contained in a family of strongly continuous unitary representations on
Hilbert spaces exactly when it is unitarily equivalent to the restriction of a member of the family
to a closed invariant subspace. -/
theorem IsTopologicallyIrreducible.weaklyContainedInFamily_iff_exists_subrepresentation
    {V : Type*} {H : ι → Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {σ : ContRepresentation ℂ G V} {π : ∀ i, ContRepresentation ℂ G (H i)}
    (hirr : σ.IsTopologicallyIrreducible) (hσu : σ.IsUnitary) (hπu : ∀ i, (π i).IsUnitary)
    (hπ : ∀ i (w : H i), Continuous fun g ↦ π i g w) :
    σ.WeaklyContainedInFamily π ↔
      ∃ i, ∃ (S : Submodule ℂ (H i)) (hS : ∀ g, ∀ w ∈ S, π i g w ∈ S),
        IsClosed (S : Set (H i)) ∧ σ.UnitarilyEquivalent (subrepresentation (π i) S hS) := by
  refine ⟨fun h ↦ ?_, fun ⟨i, S, hS, _, h⟩ ↦
    h.weaklyContainedIn.trans_family
      (subrepresentation_weaklyContainedIn (π i) S hS).weaklyContainedInFamily⟩
  obtain ⟨i, T, hT⟩ := (hirr.weaklyContainedInFamily_iff_exists_ne_zero hσu hπu hπ).1 h
  exact ⟨i, hirr.exists_unitarilyEquivalent_subrepresentation hσu (hπu i) hT⟩

/-- **Weak containment is containment for irreducible representations of a compact group.** A
topologically irreducible unitary representation of a compact group on a complex Hilbert space is
weakly contained in a strongly continuous unitary representation `τ` on a Hilbert space exactly
when it is unitarily equivalent to the restriction of `τ` to a closed invariant subspace. -/
theorem IsTopologicallyIrreducible.weaklyContainedIn_iff_exists_subrepresentation {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] {σ : ContRepresentation ℂ G V}
    {τ : ContRepresentation ℂ G W} (hirr : σ.IsTopologicallyIrreducible) (hσu : σ.IsUnitary)
    (hτu : τ.IsUnitary) (hτ : ∀ w, Continuous fun g ↦ τ g w) :
    σ.WeaklyContainedIn τ ↔ ∃ (S : Submodule ℂ W) (hS : ∀ g, ∀ w ∈ S, τ g w ∈ S),
      IsClosed (S : Set W) ∧ σ.UnitarilyEquivalent (subrepresentation τ S hS) := by
  rw [weaklyContainedIn_iff_family,
    hirr.weaklyContainedInFamily_iff_exists_subrepresentation hσu (fun _ ↦ hτu) fun _ ↦ hτ,
    exists_const]

end ContRepresentation
