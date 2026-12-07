/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Componentwise.Topology
public import TauCeti.RingTheory.NovikovSeries.PeriodKernel

/-!
# Cutoff continuity of torsion in the Novikov field components

Let `N : H →+ ℝ` be a period homomorphism and `e : H ≃+ F × T` a splitting of the exponent group
whose second factor lies in the period kernel, with `N` injective on `F`. The torsion of a based
complex over the Novikov ring `Nov(R, H, N)` lives in a total ring of fractions `Q`, as the
componentwise torsion `HomologicalComplex.componentwiseReidemeisterTorsion`. When the group ring
`R[T]` is reduced with finitely many minimal primes, `Q` embeds into the finite product of the
Novikov fields `Nov(Frac(R[T] ⧸ 𝔭), F, N|F)` over the minimal primes `𝔭` of `R[T]`
(`TauCeti.NovikovSeries.splitFractionReduction`), and each torsion is read there one component at
a time.

Each of these Novikov fields is a topological field for its period topology
(`TauCeti.NovikovSeries.continuousInv₀_of_isField`): a series close to a nonzero series `a` is a
unit, and its inverse is close to `a⁻¹`. On series, the embedding is the splitting followed by the
reduction of the coefficients, and is continuous
(`TauCeti.NovikovSeries.continuous_splitFractionReduction_comp_algebraMap`). So torsion is
continuous in the period topology on each component where the limiting complex is acyclic, with a
fixed nonvanishing square-minor chart: if the matrices of the differentials of a family of based
complexes converge in the period topology, that is, agree below every period cutoff from some point
on, then the components of their torsions converge to the components of the limiting torsion
(`TauCeti.NovikovSeries.tendsto_splitFractionReduction_componentwiseReidemeisterTorsion`). This is
the cutoff continuity of torsion of Hutchings: changes of the differentials of high period change
the torsion only in high period. The same holds for the torsion of based two-periodic complexes,
such as the Floer–Novikov complexes of symplectomorphisms
(`TauCeti.NovikovSeries.tendsto_splitFractionReduction_componentwiseParityTorsion`).

On a component where the limiting complex is not acyclic, its torsion component is `0`, while
nearby complexes may be acyclic there with large torsion: for the two-term complex `F → F` given by
`a`, the torsion is `0` at `a = 0` and `t⁻ᵐ` at `a = tᵐ`. No statement is made on such components.

## Main results

* `TauCeti.NovikovSeries.tendsto_splitFractionReduction_componentwiseReidemeisterTorsion`: cutoff
  continuity of the component of the torsion of based complexes in a Novikov field component.
* `TauCeti.NovikovSeries.tendsto_splitFractionReduction_componentwiseParityTorsion`: the same for
  based two-periodic complexes.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  Section 2.1, Definition 2.6 and Lemma 2.8.
-/

public section

open Filter Topology HomologicalComplex Module

namespace TauCeti

namespace NovikovSeries

variable {R H F T : Type*} [CommRing R] [AddCommGroup H] [AddCommGroup F] [AddCommGroup T]
  {N : H →+ ℝ} {e : H ≃+ F × T} (hN : ∀ t, N (e.symm (0, t)) = 0)
  [IsReduced (AddMonoidAlgebra R T)] (hfin : (minimalPrimes (AddMonoidAlgebra R T)).Finite)
  (hinj : Function.Injective (splitPeriod N e))
  (Q : Type*) [CommRing Q] [Algebra (NovikovSeries R H N) Q]
  [IsFractionRing (NovikovSeries R H N) Q] [IsArtinianRing Q] [IsReduced Q]
  {α : Type*} {l : Filter α}

/-- **Cutoff continuity of torsion in a Novikov field component.** Let `C a` be bounded based
complexes over `Nov(R, H, N)`, with fixed ranks, whose differential matrices converge in the period
topology to those of `C₀`. If the base change of `C₀` to the Novikov field component at `𝔭` has a
nonvanishing square-minor chart, then the components at `𝔭` of the torsions of the `C a`, read in
the product of Novikov fields through `TauCeti.NovikovSeries.splitFractionReduction`, converge in
the period topology to the component of the torsion of `C₀`. -/
theorem tendsto_splitFractionReduction_componentwiseReidemeisterTorsion
    {n q p : ℤ → ℕ} {hn : ∀ i, n i = q i + p i} {hpq : ∀ j, p (j + 1) = q j}
    {C : α → ChainComplex (ModuleCat (NovikovSeries R H N)) ℤ}
    {C₀ : ChainComplex (ModuleCat (NovikovSeries R H N)) ℤ}
    {c : ∀ a i, Basis (Fin (n i)) (NovikovSeries R H N) ((C a).X i)}
    {c₀ : ∀ i, Basis (Fin (n i)) (NovikovSeries R H N) (C₀.X i)}
    (hsupp : {i | n i ≠ 0}.Finite)
    (hd : ∀ j r k, Tendsto
      (fun a ↦ LinearMap.toMatrix (c a (j + 1)) (c a j) ((C a).d (j + 1) j).hom r k)
      l (𝓝 (LinearMap.toMatrix (c₀ (j + 1)) (c₀ j) (C₀.d (j + 1) j).hom r k)))
    (𝔭 : minimalPrimes (AddMonoidAlgebra R T))
    (hA : letI := (isField_fractionRing_quotient hinj 𝔭).toField
      ∀ j, (torsionMinor (C₀.matrixBaseChangeBasis c₀
        (((Pi.evalRingHom _ 𝔭).comp (splitFractionReduction hN hfin hinj Q)).comp
          (algebraMap (NovikovSeries R H N) Q))) hn hpq j).det ≠ 0) :
    Tendsto (fun a ↦ splitFractionReduction hN hfin hinj Q
        ((C a).componentwiseReidemeisterTorsion (c a) (algebraMap _ Q)) 𝔭) l
      (𝓝 (splitFractionReduction hN hfin hinj Q
        (C₀.componentwiseReidemeisterTorsion c₀ (algebraMap _ Q)) 𝔭)) := by
  let := (isField_fractionRing_quotient hinj 𝔭).toField
  have := continuousInv₀_of_isField (isField_fractionRing_quotient hinj 𝔭)
  exact tendsto_map_componentwiseReidemeisterTorsion
    (g := (Pi.evalRingHom _ 𝔭).comp (splitFractionReduction hN hfin hinj Q))
    ((continuous_apply 𝔭).comp (continuous_splitFractionReduction_comp_algebraMap hN hfin hinj Q))
    hsupp hd hA

/-- **Cutoff continuity of the torsion of two-periodic complexes in a Novikov field component.**
Let `C a` be based two-periodic complexes over `Nov(R, H, N)`, with fixed ranks, whose two
differential matrices converge in the period topology to those of `C₀`. If the base change of `C₀`
to the Novikov field component at `𝔭` has a nonvanishing square-minor chart, then the components at
`𝔭` of the torsions of the `C a`, read in the product of Novikov fields through
`TauCeti.NovikovSeries.splitFractionReduction`, converge in the period topology to the component of
the torsion of `C₀`. -/
theorem tendsto_splitFractionReduction_componentwiseParityTorsion
    {n q p : ZMod 2 → ℕ} {hn : ∀ i, n i = q i + p i} {hpq : ∀ i, p (i + 1) = q i}
    {C : α → HomologicalComplex (ModuleCat (NovikovSeries R H N)) (ComplexShape.up (ZMod 2))}
    {C₀ : HomologicalComplex (ModuleCat (NovikovSeries R H N)) (ComplexShape.up (ZMod 2))}
    {c : ∀ a i, Basis (Fin (n i)) (NovikovSeries R H N) ((C a).X i)}
    {c₀ : ∀ i, Basis (Fin (n i)) (NovikovSeries R H N) (C₀.X i)}
    (hd : ∀ i r k, Tendsto
      (fun a ↦ LinearMap.toMatrix (c a (i + 1)) (c a i) ((C a).d (i + 1) i).hom r k)
      l (𝓝 (LinearMap.toMatrix (c₀ (i + 1)) (c₀ i) (C₀.d (i + 1) i).hom r k)))
    (𝔭 : minimalPrimes (AddMonoidAlgebra R T))
    (hA : letI := (isField_fractionRing_quotient hinj 𝔭).toField
      ∀ i, (parityTorsionMinor (C₀.matrixBaseChangeBasis c₀
        (((Pi.evalRingHom _ 𝔭).comp (splitFractionReduction hN hfin hinj Q)).comp
          (algebraMap (NovikovSeries R H N) Q))) hn hpq i).det ≠ 0) :
    Tendsto (fun a ↦ splitFractionReduction hN hfin hinj Q
        ((C a).componentwiseParityTorsion (c a) (algebraMap _ Q)) 𝔭) l
      (𝓝 (splitFractionReduction hN hfin hinj Q
        (C₀.componentwiseParityTorsion c₀ (algebraMap _ Q)) 𝔭)) := by
  let := (isField_fractionRing_quotient hinj 𝔭).toField
  have := continuousInv₀_of_isField (isField_fractionRing_quotient hinj 𝔭)
  exact tendsto_map_componentwiseParityTorsion
    (g := (Pi.evalRingHom _ 𝔭).comp (splitFractionReduction hN hfin hinj Q))
    ((continuous_apply 𝔭).comp (continuous_splitFractionReduction_comp_algebraMap hN hfin hinj Q))
    hd hA

end NovikovSeries

end TauCeti
