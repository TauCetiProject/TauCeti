/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.LinearAlgebra.SesquilinearForm.Doubling.Siegel.Iwasawa
public import TauCeti.RepresentationTheory.DegeneratePrincipalSeries.Siegel.CompactPicture
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Star.SelfAdjoint.BaseChange
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.Localization.Integral
import TauCeti.RingTheory.Valuation.Integral.ReducedArtinian
import TauCeti.Topology.Algebra.Module.FullLattice

/-!
# An open supplement of the Siegel parabolic, and the compact picture

Let `F` be a topological field with an open valuation subring `O`, such as a non-archimedean local
field, in which `2 ≠ 0`, `E / F` a quadratic étale algebra with involution, that is, a quadratic
field extension or `F × F`, and `V ≠ 0` a signed hermitian space over `E`. The compact picture of
the degenerate principal series `I(χ, s)` of the similitude group `GU(W)` of `W = V ⊕ (-V)`
(`TauCeti.SignedHermitianSpace.siegelCompactPictureEquiv`) needs an open subgroup `K` with
`GU(W) = P K`, for the Siegel parabolic `P`, such that the absolute values `|ν|` of the multiplier
and `|det Δ|_E` of the determinant on the diagonal are trivial on `P ∩ K`. This file constructs one:
the stabilizer `K` of the lattice `Λ(L)` of `W` attached to a lattice `L` of `V` over the maximal
order `𝒪_E` of `E`, the integral closure of `O`
(`TauCeti.SignedHermitianSpace.siegelLatticeStabilizer`).

The equality `GU(W) = P K` is the Iwasawa decomposition
(`TauCeti.SignedHermitianSpace.siegelParabolic_mul_siegelLatticeStabilizer_eq_univ`). It applies
because `𝒪_E` is a Bézout ring with total ring of fractions `E`. The residue characteristic of `O`
may be `2`, and `E` may be ramified.

## Main results

* `TauCeti.SignedHermitianSpace.isOpen_siegelLatticeStabilizer`: the stabilizer of `Λ(L)` is open in
  `GU(W)`, when the coefficient ring of `L` is open in `E`.
* `TauCeti.SignedHermitianSpace.exists_isOpen_siegelParabolic_mul_eq_univ`: there is an open
  subgroup `K` with `GU(W) = P K` on which `|ν|` is trivial, and with `|det Δ|_E` trivial on
  `P ∩ K`, for every multiplicative `v = |·|` on `F` bounded by `1` on `O`.
* `TauCeti.SignedHermitianSpace.exists_isOpen_forall_nonempty_equiv_siegelCompactPicture`: there is
  an open subgroup `K` such that every `I(χ, s)`, restricted to `K`, is isomorphic to the compact
  picture on `K`, which does not involve `s`.

## References

* E. Eischen, M. Harris, J.-S. Li and C. Skinner, *p-adic L-functions for unitary groups*,
  Forum Math. Pi 8 (2020), §4.1.2.
* [J. Tits, *Reductive groups over local fields*], §3.3.2.
-/

public section

open Module
open scoped NNReal Pointwise

namespace TauCeti.SignedHermitianSpace

/-! ### The stabilizer of the lattice is open -/

section Open

variable {R F E V : Type*} [CommRing R] [IsBezout R] [CommRing F] [CommRing E]
  [Algebra F E] [Algebra R E] [IsFractionRing R E] [Invertible (2 : E)]
  [AddCommGroup V] [Module E V] [Module.Free E V] [Module.Finite E V] [Module R V]
  [IsScalarTower R E V] {σ : E →+* E} [RingHomInvPair σ σ] {ε : ℤˣ}
  {H : SignedHermitianSpace E V σ ε}
  [TopologicalSpace E] [IsTopologicalRing E] [TopologicalSpace F]

/-- **The stabilizer of `Λ(L)` is open** in the similitude group of `V ⊕ (-V)`, for a full lattice
`L` of `V` over a ring `R` whose image in `E` is open. -/
theorem isOpen_siegelLatticeStabilizer (hR : IsOpen (Set.range (algebraMap R E)))
    (hσ : ∀ r : R, σ (algebraMap R E r) ∈ (1 : Submodule R E)) (L : Submodule R V)
    [L.IsFullLattice E] :
    IsOpen (H.siegelLatticeStabilizer hσ L F : Set (H.form.doubled.similitudeGroup F)) := by
  have := isFullLattice_siegelLattice (H := H) hσ L
  have h := Submodule.IsFullLattice.isOpen_stabilizer_of_isOpen_range_algebraMap
    (H.siegelLattice hσ L) hR
  rw [siegelLatticeStabilizer_eq_comap, Subgroup.coe_comap]
  exact h.preimage <| (continuous_fst.comp continuous_subtypeVal).congr fun g ↦
    (H.form.doubled.similitudeToLinearEquiv_apply F g).symm

end Open

/-! ### The maximal order of a quadratic étale algebra -/

section Integral

variable {F E : Type*} [Field F] [CommRing E] [Algebra F E] {O : ValuationSubring F}

/-- An involution of `E` fixing `F` preserves integrality over `O`. -/
private theorem isIntegral_star [StarMul F] [TrivialStar F] [StarRing E] [StarModule F E] {x : E}
    (hx : IsIntegral O x) : IsIntegral O (star x) := by
  let : StarRing O := starRingOfComm
  have : StarModule O E := ⟨fun r x ↦
    (star_smul (r : F) x).trans (congrArg (· • star x) (star_trivial (r : F)))⟩
  exact hx.star

/-- If the images in `E` of two elements of `F` with product `1` are integral over `O`, the first
has absolute value `1`. -/
private theorem abs_eq_one_of_isIntegral [Nontrivial E] {v : F →*₀ ℝ≥0} (hv : ∀ x ∈ O, v x ≤ 1)
    {x y : F} (hxy : x * y = 1) (hx : IsIntegral O (algebraMap F E x))
    (hy : IsIntegral O (algebraMap F E y)) : v x = 1 := by
  have key {x : F} (hx : IsIntegral O (algebraMap F E x)) : v x ≤ 1 := by
    obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1
      ((isIntegral_algHom_iff (IsScalarTower.toAlgHom O F E) (algebraMap F E).injective).1 hx)
    exact hv z z.property
  have h : v x * v y = 1 := by rw [← map_mul, hxy, map_one]
  refine le_antisymm (key hx) (h.symm.trans_le ?_)
  exact (mul_le_mul_right (key hy) _).trans_eq (mul_one _)

end Integral

section Quadratic

variable {F E V : Type*} [Field F] [StarMul F] [TrivialStar F] [CommRing E] [StarRing E]
  [Algebra F E] [StarModule F E] [AddCommGroup V] [Module E V] [Module F V]
  [IsScalarTower F E V] [Module.Free E V] [Module.Finite E V] [Invertible (2 : E)] {ε : ℤˣ}
  (H : SignedHermitianSpace E V (starRingEnd E) ε)
  [TopologicalSpace F] [IsTopologicalRing F]
  [TopologicalSpace E] [IsModuleTopology F E]

omit [Module F V] [IsScalarTower F E V] in
/-- **An open supplement of the Siegel parabolic.** Let `O` be an open valuation subring of `F`, for
instance the ring of integers of a non-archimedean local field, `E / F` a quadratic étale algebra
in which `2` is invertible, and `V ≠ 0`. The similitude group `GU(W)` of `W = V ⊕ (-V)` has an open
subgroup `K` with `GU(W) = P K` for the Siegel parabolic `P`, such that for every multiplicative
`v = |·| : F → ℝ≥0` bounded by `1` on `O` the multipliers of the elements of `K` satisfy `|ν| = 1`
and the elements of `P ∩ K` satisfy `|det Δ|_E = 1`. -/
theorem exists_isOpen_siegelParabolic_mul_eq_univ [Nontrivial V]
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) (O : ValuationSubring F) (hO : IsOpen (O : Set F)) :
    ∃ K : Subgroup (H.form.doubled.similitudeGroup F),
      IsOpen (K : Set (H.form.doubled.similitudeGroup F)) ∧
      ((H.form.siegelParabolic F).subgroupOf (H.form.doubled.similitudeGroup F) : Set _) *
        (K : Set (H.form.doubled.similitudeGroup F)) = Set.univ ∧
      ∀ v : F →*₀ ℝ≥0, (∀ x ∈ O, v x ≤ 1) →
        (∀ g ∈ K, v ((g : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F) = 1) ∧
        ∀ p : H.form.siegelParabolic F, Subgroup.inclusion (H.form.siegelParabolic_le F) p ∈ K →
          v (Algebra.norm F (LinearMap.det (H.form.siegelDiagHom F p : Module.End E V))) = 1 := by
  have := Module.nontrivial E V
  have : Invertible (2 : F) := invertibleOfNonzero fun h2 ↦
    (isUnit_of_invertible (2 : E)).ne_zero <| by
      rw [← map_ofNat (algebraMap F E) 2, h2, map_zero]
  have := isQuadraticExtension_of_mem_skewAdjoint hfix ht
  have : Module.Finite F E :=
    Module.finite_of_finrank_eq_succ (Algebra.IsQuadraticExtension.finrank_eq_two F E)
  have := IsModuleTopology.isTopologicalRing F E
  have := isReduced_of_mem_skewAdjoint hfix ht
  have := isFractionRing_integralClosure O F E
  have hR : IsOpen (Set.range (algebraMap (integralClosure O E) E)) :=
    (Subtype.range_coe (s := (integralClosure O E : Set E))).symm ▸
      Submodule.isOpen_integralClosure (A := F) (nonZeroDivisors O)
        ((Subtype.range_coe (s := (O : Set F))).symm ▸ hO) E
  -- the lattice spanned by a basis of `V` over the maximal order
  let L : Submodule (integralClosure O E) V :=
    Submodule.span _ (Set.range (Module.Free.chooseBasis E V))
  have : L.IsFullLattice E := (Module.Free.chooseBasis E V).isFullLattice_span_range
  have hσ (r : integralClosure O E) : starRingEnd E (algebraMap _ E r) ∈
      (1 : Submodule (integralClosure O E) E) :=
    Submodule.mem_one.2 ⟨⟨_, isIntegral_star r.property⟩, rfl⟩
  refine ⟨H.siegelLatticeStabilizer hσ L F,
    isOpen_siegelLatticeStabilizer hR hσ L,
    siegelParabolic_mul_siegelLatticeStabilizer_eq_univ hσ L,
    fun v hv ↦ ⟨fun g hg ↦ ?_, fun p hp ↦ ?_⟩⟩
  · -- the multipliers of `g` and `g⁻¹` are integral
    have key {g} (hg : g ∈ H.siegelLatticeStabilizer hσ L F) : IsIntegral O
        (algebraMap F E ((g : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F)) := by
      obtain ⟨u, hu⟩ := exists_units_algebraMap_eq_multiplier hg
      exact hu ▸ (u : integralClosure O E).property
    exact abs_eq_one_of_isIntegral hv (Units.mul_inv _) (key hg) (key (inv_mem hg))
  · -- and so are the norms of the determinants of `Δ(p)` and `Δ(p⁻¹)`
    have key {p} (hp : Subgroup.inclusion (H.form.siegelParabolic_le F) p ∈
        H.siegelLatticeStabilizer hσ L F) : IsIntegral O (algebraMap F E (Algebra.norm F
          (LinearMap.det (H.form.siegelDiagHom F p : Module.End E V)))) := by
      obtain ⟨u, hu⟩ := exists_units_algebraMap_eq_det_siegelDiagHom hp
      have h : IsIntegral O (LinearMap.det (H.form.siegelDiagHom F p : Module.End E V)) :=
        hu ▸ (u : integralClosure O E).property
      rw [algebraMap_norm_eq_star_mul_self hfix ht]
      exact (isIntegral_star h).mul h
    refine abs_eq_one_of_isIntegral hv ?_ (key hp) (key (p := p⁻¹) (by
      rw [map_inv]; exact inv_mem hp))
    rw [← map_mul, ← LinearEquiv.coe_det, ← LinearEquiv.coe_det, ← Units.val_mul, ← map_mul,
      ← map_mul, mul_inv_cancel, map_one, map_one, Units.val_one, map_one]

/-- **Every `I(χ, s)` has the same compact picture.** Let `O` be an open valuation subring of `F`,
for instance the ring of integers of a non-archimedean local field, `E / F` a quadratic étale
algebra in which `2` is invertible, `V ≠ 0`, and `v = |·| : F → ℝ≥0` multiplicative and bounded by
`1` on `O`. There is an open subgroup `K` of the similitude group of `V ⊕ (-V)` such that for every
`χ` and `s` the restriction of the degenerate principal series `I(χ, s)` to `K` is isomorphic to
the compact picture `siegelCompactPicture F K χ`, which does not depend on `s`. -/
theorem exists_isOpen_forall_nonempty_equiv_siegelCompactPicture [IsTopologicalRing E]
    [Nontrivial V]
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) (O : ValuationSubring F) (hO : IsOpen (O : Set F))
    {v : F →*₀ ℝ≥0} (hv : ∀ x ∈ O, v x ≤ 1) :
    ∃ K : Subgroup (H.form.doubled.similitudeGroup F),
      IsOpen (K : Set (H.form.doubled.similitudeGroup F)) ∧
      ∀ (χ : Eˣ →* ℂˣ) (s : ℂ), Nonempty (Representation.Equiv
        ((H.siegelDegeneratePrincipalSeries F v χ s).toRepresentation.comp K.subtype)
        (H.siegelCompactPicture F K χ).toRepresentation) := by
  have := Module.nontrivial E V
  obtain ⟨K, hKo, hPK, hK⟩ := H.exists_isOpen_siegelParabolic_mul_eq_univ hfix ht O hO
  exact ⟨K, hKo, fun χ s ↦ ⟨H.siegelCompactPictureEquiv hfix ht hKo hPK
    (fun p hp ↦ (hK v hv).1 _ hp) (hK v hv).2 χ s⟩⟩

end Quadratic

end TauCeti.SignedHermitianSpace
