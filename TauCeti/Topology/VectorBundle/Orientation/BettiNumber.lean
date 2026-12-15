/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.EulerCharacteristic
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.AlgebraicTopology.Singular.Twisted.Basic
public import TauCeti.AlgebraicTopology.Singular.Twisted.Constant.Basic
public import TauCeti.Topology.VectorBundle.Orientation.TwistedHomology.Basic

/-!
# Betti numbers with coefficients in the orientation local system

Let `E → B` be a real vector bundle and `o(E)` its orientation local system
(`TauCeti.VectorBundleOrientationCover.signLocalSystem`), with coefficients in a ring `K`: its
fibre over `b` is a copy of `K` whose two generators are the two orientations of `E_b`. The
ranks `rank Hⱼ(B; o(E) ⊗ K)` of the homology of `B` with these coefficients are the twisted
Betti numbers of `B`. They are the coefficients through which a bundle that need not be
orientable enters the Thom isomorphism `Hⱼ₊ᵣ(E, E₀; K) ≅ Hⱼ(B; o(E) ⊗ K)` of a bundle of rank `r`,
and so the contribution of a critical submanifold `B` with negative normal bundle `E` to the
Morse–Bott inequalities. This file compares them with the ordinary Betti numbers
`TauCeti.bettiNumber K B j`.

* An orientation of `E` trivializes `o(E)`, so it identifies `Hⱼ(B; o(E) ⊗ K)` with the ordinary
  singular homology of `B` (`TauCeti.VectorBundleOrientation.twistedHomologySignLocalSystemIso`),
  and the twisted Betti numbers are the ordinary ones
  (`TauCeti.VectorBundleOrientation.finrank_twistedHomology_signLocalSystem`).
* If `2 = 0` in `K`, as for `K = 𝔽₂`, the system `o(E)` is constant with no orientation
  (`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfTwoEqZero`), so the same holds for
  every bundle
  (`TauCeti.VectorBundleOrientationCover.twistedHomologySignLocalSystemIsoOfTwoEqZero` and
  `TauCeti.VectorBundleOrientationCover.finrank_twistedHomology_signLocalSystem_of_two_eq_zero`).
* Otherwise the twist is visible already in degree zero: over a connected, locally path-connected
  base and a commutative ring `K` with `2 ≠ 0`, `rank H₀(B; o(E) ⊗ K)` is `1` if `E` is orientable
  and `0` otherwise
  (`TauCeti.VectorBundleOrientationCover.finrank_twistedHomology_zero_signLocalSystem`),
  while the ordinary zeroth Betti number of such a base is `1`. For the Möbius line over the
  circle, which is not orientable, the twisted zeroth Betti number over `ℚ` is `0`.
* The twist never changes the alternating sum: since every fibre of `o(E)` has rank one, over a
  division ring and a base of finite CW type `∑ⱼ (-1)ʲ dim Hⱼ(B; o(E) ⊗ K)` is the Euler
  characteristic `χ(B)`
  (`TauCeti.VectorBundleOrientationCover.finsum_finrank_twistedHomology_signLocalSystem`).
  For the Möbius line over the circle over `ℚ` both sides vanish, although the twisted and the
  ordinary Betti numbers differ in degrees `0` and `1`.

Relabelling the frames of a bundle of rank `r` by `ULift (Fin r)`, which moves its model fibre to
any universe, changes neither its orientation local system nor the dimensions of the homology with
coefficients in it
(`TauCeti.VectorBundleOrientationCover.finrank_twistedHomology_signLocalSystem_uLift`).

The comparisons with `TauCeti.bettiNumber`, which takes the coefficient ring and the space in a
common universe, are stated with the base, the fibres of `E` and the coefficients in one universe
containing the index type of orientations, so that `Fin r` indexes the orientations over a base in
any universe.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.H (homology with local coefficients and the
  orientation system).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §12 (the orientation double cover and twisted coefficients).
-/

public section

noncomputable section

open Bundle CategoryTheory Module

namespace TauCeti

open LocalCoefficientSystem

section Iso

universe u uB uE uι

variable {B : Type uB} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type uE} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type uι} [Fintype ι] {R : Type u} [Ring R] (hι : Fintype.card ι = finrank ℝ F)

/-- The orientation local system indexed by `Fin n` is independent of the expression for `n`.
Both indexing types have cardinality equal to the fibre dimension. -/
theorem VectorBundleOrientationCover.signLocalSystem_fin_congr {m n : ℕ}
    (hm : Fintype.card (Fin m) = finrank ℝ F) (hn : Fintype.card (Fin n) = finrank ℝ F) :
    signLocalSystem F E R hm = signLocalSystem F E R hn := by
  have : m = n := by simpa using hm.trans hn.symm
  subst n
  rfl

/-- An orientation `o` of `E` identifies the homology of `B` with coefficients in the orientation
local system with the singular homology of `B` with coefficients in `R`, through the
trivialization of the orientation local system given by `o`
(`TauCeti.VectorBundleOrientation.signLocalSystemIso`). -/
def VectorBundleOrientation.twistedHomologySignLocalSystemIso (o : VectorBundleOrientation F E ι)
    (n : ℕ) :
    twistedHomology.{u, uB, max uE uι u} (VectorBundleOrientationCover.signLocalSystem F E R hι) n ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max uB uE uι u} R) n).obj
        (ModuleCat.of R (ULift.{max uB uE uι} R))).obj (TopCat.of B) :=
  asIso (twistedHomologyCoefficientMap (signLocalSystemIso hι o).hom n) ≪≫
    twistedHomologyConstantIso (TopCat.of B) _ n

/-- The identification of homology twisted by the orientation local system with singular homology
given by `o` is the map induced by the trivialization given by `o`, followed by the comparison of
twisted homology with constant coefficients and singular homology. -/
theorem VectorBundleOrientation.twistedHomologySignLocalSystemIso_hom
    (o : VectorBundleOrientation F E ι) (n : ℕ) :
    (twistedHomologySignLocalSystemIso (R := R) hι o n).hom =
      twistedHomologyCoefficientMap (signLocalSystemIso hι o).hom n ≫
        (twistedHomologyConstantIso (TopCat.of B) _ n).hom :=
  (rfl)

/-- If `2 = 0` in `R`, the homology of `B` with coefficients in the orientation local system is
the singular homology of `B` with coefficients in `R`, for every bundle, through the
trivialization of the orientation local system in characteristic two
(`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfTwoEqZero`). -/
def VectorBundleOrientationCover.twistedHomologySignLocalSystemIsoOfTwoEqZero
    [FiniteDimensional ℝ F] (h2 : (2 : R) = 0) (n : ℕ) :
    twistedHomology.{u, uB, max uE uι u} (signLocalSystem F E R hι) n ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max uB uE uι u} R) n).obj
        (ModuleCat.of R (ULift.{max uB uE uι} R))).obj (TopCat.of B) :=
  asIso (twistedHomologyCoefficientMap (signLocalSystemIsoOfTwoEqZero hι h2).hom n) ≪≫
    twistedHomologyConstantIso (TopCat.of B) _ n

/-- The identification in characteristic two of homology twisted by the orientation local system
with singular homology is the map induced by the trivialization of the orientation local system,
followed by the comparison of twisted homology with constant coefficients and singular
homology. -/
theorem VectorBundleOrientationCover.twistedHomologySignLocalSystemIsoOfTwoEqZero_hom
    [FiniteDimensional ℝ F] (h2 : (2 : R) = 0) (n : ℕ) :
    (twistedHomologySignLocalSystemIsoOfTwoEqZero (F := F) (E := E) hι h2 n).hom =
      twistedHomologyCoefficientMap (signLocalSystemIsoOfTwoEqZero (F := F) (E := E) hι h2).hom n ≫
        (twistedHomologyConstantIso (TopCat.of B) _ n).hom :=
  (rfl)

open scoped Classical in
/-- **The twist in degree zero.** Over a connected, locally path-connected base and a
commutative ring `K` in which `2 ≠ 0`, the zeroth homology with coefficients in the orientation
local system has rank `1` if `E` is orientable and `0` otherwise. In the latter case the homology
can still be nonzero, for example `ℤ/2ℤ` over `ℤ`. -/
theorem VectorBundleOrientationCover.finrank_twistedHomology_zero_signLocalSystem
    [ConnectedSpace B] [LocallyPathConnectedSpace B] {K : Type u}
    [CommRing K] (h2 : (2 : K) ≠ 0) :
    finrank K (twistedHomology.{u, uB, max uE uι u} (signLocalSystem F E K hι) 0) =
      if Nonempty (VectorBundleOrientation F E ι) then 1 else 0 := by
  have : Nontrivial K := ⟨2, 0, h2⟩
  have : PathConnectedSpace B := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  split_ifs with h
  · exact ((VectorBundleOrientation.twistedHomology₀Equiv hι h.some b).finrank_eq).trans
      (finrank_self K)
  -- An empty index type always gives the positive orientation.
  have : Nonempty ι := not_isEmpty_iff.1 fun _ ↦ h ⟨VectorBundleOrientation.positive F E ι⟩
  have : FiniteDimensional ℝ F := finite_of_finrank_pos (hι ▸ Fintype.card_pos)
  -- Multiplication by the nonzero scalar 2 kills every class in K ⧸ 2K.
  obtain ⟨q, -⟩ := surjective_proj (F := F) (E := E) hι b
  rw [(twistedHomology₀EquivQuotientTwo hι (not_nonempty_iff.1 h) q.orientation).finrank_eq]
  refine finrank_eq_zero_of_rank_eq_zero (rank_eq_zero_iff.2 fun x ↦ ⟨2, h2, ?_⟩)
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _)), zero_mul]

end Iso

section BettiNumber

universe u uι

variable {B : Type (max u uι)} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type (max u uι)} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type uι} [Fintype ι] {K : Type (max u uι)} [Ring K] (hι : Fintype.card ι = finrank ℝ F)

/-- **Twisted Betti numbers of an orientable bundle.** If `E` is orientable, the homology of `B`
with coefficients in the orientation local system has the ordinary Betti numbers of `B`. -/
theorem VectorBundleOrientation.finrank_twistedHomology_signLocalSystem
    (o : VectorBundleOrientation F E ι) (n : ℕ) :
    finrank K (twistedHomology (VectorBundleOrientationCover.signLocalSystem F E K hι) n) =
      bettiNumber K B n :=
  (twistedHomologySignLocalSystemIso hι o n).toLinearEquiv.finrank_eq.trans
    (finrank_singularHomology_uLift_eq_bettiNumber K B n)

/-- **Twisted Betti numbers in characteristic two.** If `2 = 0` in `K`, as for `K = 𝔽₂`, the
homology of `B` with coefficients in the orientation local system of any bundle has the ordinary
Betti numbers of `B`. -/
theorem VectorBundleOrientationCover.finrank_twistedHomology_signLocalSystem_of_two_eq_zero
    [FiniteDimensional ℝ F] (h2 : (2 : K) = 0) (n : ℕ) :
    finrank K (twistedHomology (signLocalSystem F E K hι) n) = bettiNumber K B n :=
  (twistedHomologySignLocalSystemIsoOfTwoEqZero hι h2 n).toLinearEquiv.finrank_eq.trans
    (finrank_singularHomology_uLift_eq_bettiNumber K B n)

end BettiNumber

section ULift

universe u uB uE w

/-- **Relabelling the frames by `ULift (Fin r)`.** Moving the model fibre of a vector bundle `E` of
rank `r` to another universe, by relabelling its frames by `ULift (Fin r)`, does not change its
twisted Betti numbers. If the identity of the fibres is continuous from the total space with model
fibre `ULift (Fin r) → ℝ` to that with model fibre `Fin r → ℝ`, the homologies with coefficients in
the two orientation local systems, with orientations indexed by `Fin |ULift (Fin r)|` and by
`Fin r`, have the same dimension. -/
theorem VectorBundleOrientationCover.finrank_twistedHomology_signLocalSystem_uLift
    {B : Type uB} [TopologicalSpace B] {E : B → Type uE} [∀ b, AddCommMonoid (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] {r : ℕ}
    [TopologicalSpace (TotalSpace (Fin r → ℝ) E)] [FiberBundle (Fin r → ℝ) E]
    [VectorBundle ℝ (Fin r → ℝ) E] [TopologicalSpace (TotalSpace (ULift.{w} (Fin r) → ℝ) E)]
    [FiberBundle (ULift.{w} (Fin r) → ℝ) E] [VectorBundle ℝ (ULift.{w} (Fin r) → ℝ) E]
    (hφ : Continuous fun v : TotalSpace (ULift.{w} (Fin r) → ℝ) E ↦
      TotalSpace.mk' (Fin r → ℝ) v.proj v.snd)
    {K : Type u} [Ring K] (m : ℕ) :
    finrank K (twistedHomology.{u, uB, max uE u} (signLocalSystem (ULift.{w} (Fin r) → ℝ) E K
      ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm)) m) =
      finrank K (twistedHomology.{u, uB, max uE u} (signLocalSystem (Fin r → ℝ) E K
        ((Fintype.card_fin _).trans (finrank_fin_fun ℝ).symm)) m) := by
  have hι : Fintype.card (Fin r) = finrank ℝ (ULift.{w} (Fin r) → ℝ) := by simp
  -- The orientations are indexed by `Fin |ULift (Fin r)|`, that is by `Fin r`.
  rw [signLocalSystem_fin_congr (E := E) (R := K) (m := Fintype.card (ULift.{w} (Fin r)))
    _ hι]
  -- The identity of the fibres identifies the two orientation local systems.
  exact (asIso (twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise K
    ((Fintype.card_fin _).trans (finrank_fin_fun ℝ).symm) hι
    (φ := fun _ ↦ ContinuousLinearEquiv.refl ℝ _) hφ).inv m)).toLinearEquiv.finrank_eq

end ULift

section EulerCharacteristic

universe u uB uE uι

variable {B : Type uB} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type uE} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type uι} [Fintype ι] (hι : Fintype.card ι = finrank ℝ F)

/-- **The Euler characteristic with orientation-twisted coefficients.** Over a division ring `K`
and a base `B` of finite CW type, the alternating sum of the dimensions of the homology of `B` with
coefficients in the orientation local system of `E` is the Euler characteristic of `B`:
`∑ⱼ (-1)ʲ dim Hⱼ(B; o(E) ⊗ K) = χ(B)`, whether or not `E` is orientable. -/
theorem VectorBundleOrientationCover.finsum_finrank_twistedHomology_signLocalSystem
    [FiniteCWType B] {K : Type u} [DivisionRing K] :
    ∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
        finrank K (twistedHomology.{u, uB, max uE uι u} (signLocalSystem F E K hι) n) =
      eulerChar B := by
  rw [finsum_finrank_twistedHomology_of_finiteCWType B _ (finrank_signLocalSystem_obj hι),
    Nat.cast_one, one_mul]

end EulerCharacteristic

end TauCeti
