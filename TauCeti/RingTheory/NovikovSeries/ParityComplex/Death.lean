/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.OrbitZeta.ReturnWord
public import TauCeti.RingTheory.NovikovSeries.ParityComplex.Cancellation

/-!
# The torsion times the zeta function at the death or birth of a pair of generators

Let `D` be an index-graded matrix of Novikov series on the deck group `H`, for an even index
character `ψ : H →+ ℤ`, with `D * D = 0`, the differential of a Floer–Novikov complex, and let
`τ(D)` be the torsion of its finite parity complex over the Novikov series `Λ` on `ker ψ`
(`TauCeti.NovikovSeries.parityComplexTorsion`), read in a reduced Artinian `Λ`-algebra `Q`. When
two generators `p` and `q`, joined by a unit entry `a = D p q`, die in a generic one-parameter
family, the complex after the death is the Schur complement `S` of `a`, and the torsion changes by
the entry `a` read in `ker ψ` (`TauCeti.NovikovSeries.exists_parityComplexTorsion_eq_of_cancel_odd`,
`TauCeti.NovikovSeries.exists_parityComplexTorsion_eq_of_cancel_even`): up to a sign `ε` with
`ε * ε = 1` in `Q`, with `i` the degree of `p`,

`τ₊ = a ^ ((-1) ^ (i + 1)) τ₋`,

where `τ₋ = τ(D)` and `τ₊ = τ(S)`. In the geometric analysis of the event, the zeta function of
the closed orbits jumps by the opposite factor, `ζ₊ = a ^ ((-1) ^ i) ζ₋`. So the torsion alone and
the zeta function alone are not invariant, but their product is: if the zeta functions satisfy
this relation, then `τ₊ ζ₊ = ε τ₋ ζ₋`
(`TauCeti.NovikovSeries.exists_parityComplexTorsion_mul_algebraMap_eq_of_cancel_odd`,
`TauCeti.NovikovSeries.exists_parityComplexTorsion_mul_algebraMap_eq_of_cancel_even`). The
identity holds in every residue field of `Q`, including those where the parity complexes are not
acyclic and both torsions vanish, with no division by the torsion. Read backwards, the same
identity is the one at the birth of the pair, with the roles of the two sides exchanged.

In the Floer–Novikov setting `a = 1 + b`, where `b = ∑ⱼ β j e^(A j)` counts the return
trajectories joining the pair, the letters `j` with signs `β j` and classes `A j` of positive
period. In the geometric analysis, the closed orbits created at the death are the closed words in
these letters, a primitive word `w` of length `d` having the class `∑_{m < d} A (w m)`. When
the `k`-fold iterate of `w` carries the sign `(∏_{m < d} -β (w m)) ^ k` for `i` odd, and its
negative for `i` even, the zeta function of the old orbits together with the closed words is
`ζ₋ (1 + b) ^ ((-1) ^ i)`
(`TauCeti.NovikovSeries.orbitZeta_sumElim_shift_mul_one_add`,
`TauCeti.NovikovSeries.orbitZeta_sumElim_shift_neg_eq_mul_one_add`, in
`TauCeti.RingTheory.NovikovSeries.OrbitZeta.ReturnWord`). With these signs the product of torsion
and zeta function is unchanged at the death
(`TauCeti.NovikovSeries.exists_parityComplexTorsion_mul_orbitZeta_eq_of_cancel_odd`,
`TauCeti.NovikovSeries.exists_parityComplexTorsion_mul_orbitZeta_eq_of_cancel_even`). That the
closed orbits created at a death are the closed words, with these signs, is the geometric
analysis of the event, and is not part of this file.

## Main results

* `TauCeti.NovikovSeries.exists_parityComplexTorsion_mul_algebraMap_eq_of_cancel_odd`,
  `TauCeti.NovikovSeries.exists_parityComplexTorsion_mul_algebraMap_eq_of_cancel_even`: if the zeta
  function jumps by `a⁻¹` when `p` is odd, respectively by `a` when `p` is even, the torsion times
  the zeta function is unchanged up to sign at the death of the pair.
* `TauCeti.NovikovSeries.exists_parityComplexTorsion_mul_orbitZeta_eq_of_cancel_odd`,
  `TauCeti.NovikovSeries.exists_parityComplexTorsion_mul_orbitZeta_eq_of_cancel_even`: the
  torsion times the zeta function at the death of a pair joined by `1 + b`, when the closed words
  in the letters of `b` are added to the orbits.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  209–244, §3.
* M. Hutchings and Y.-J. Lee, *Circle-valued Morse theory and Reidemeister torsion*,
  Geom. Topol. 3 (1999), Section 2.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311.
-/

public section

noncomputable section

namespace TauCeti.NovikovSeries

open Filter Finset Function Matrix SymbolicDynamics.FullShift

section Torsion

variable {R H : Type*} [CommRing R] [AddCommGroup H] {N : H →+ ℝ} {ψ : H →+ ℤ} {ι : Type*}
  [Fintype ι] [DecidableEq ι] {g : H} {deg : ι → ℤ} {D : Matrix ι ι (NovikovSeries R H N)}
  {p q : ι} (hg : ∀ h, ψ g ∣ ψ h) (hψ : ∀ h, Even (ψ h))
  (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (hDD : D * D = 0)
  (Q : Type*) [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  [Algebra (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q]

/-- **Torsion times zeta function at the death of a pair, odd case.** Let the entry `a = D p q` be
a unit, with `p` of odd degree, and let `ζ` and `ζ'` be the zeta functions before and after the
death of the pair, with `ζ' * a = ζ` for `a` read in the kernel of `ψ` as the entry of the parity
matrix. Then the parity torsion of the Schur complement of `a` times `ζ'` is the parity torsion of
`D` times `ζ`, up to some `ε` with `ε * ε = 1`. Read backwards, this is the identity at the birth
of the pair. -/
theorem exists_parityComplexTorsion_mul_algebraMap_eq_of_cancel_odd (ha : IsUnit (D p q))
    (hp : Odd (deg p)) {ζ ζ' : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)}
    (hζ : ζ' * parityMatrix ψ g deg D p q = ζ) :
    ∃ ε : Q, ε * ε = 1 ∧
      parityComplexTorsion ψ g (deg ∘ Subtype.val) (D.cancelPair p q) hg hψ
          (mem_gradeBy_cancelPair hD) (cancelPair_mul_self_eq_zero hDD ha) Q *
          algebraMap _ Q ζ' =
        ε * (parityComplexTorsion ψ g deg D hg hψ hD hDD Q * algebraMap _ Q ζ) := by
  obtain ⟨ε, hε, h⟩ := exists_parityComplexTorsion_eq_of_cancel_odd hg hψ hD hDD Q ha hp
  have hu : IsUnit (parityMatrix ψ g deg D p q) := by
    rw [parityMatrix_apply]
    exact isUnit_shiftToKer hg (hD p q) ha
  have hinv : algebraMap _ Q (Ring.inverse (parityMatrix ψ g deg D p q)) *
      algebraMap _ Q (parityMatrix ψ g deg D p q) = 1 := by
    rw [← _root_.map_mul, Ring.inverse_mul_cancel _ hu, _root_.map_one]
  refine ⟨ε, hε, ?_⟩
  rw [h, ← hζ, _root_.map_mul]
  grind

/-- **Torsion times zeta function at the death of a pair, even case.** Let the entry `a = D p q`
be a unit, with `p` of even degree, and let `ζ` and `ζ'` be the zeta functions before and after
the death of the pair, with `ζ' = ζ * a` for `a` read in the kernel of `ψ` as the entry of the
parity matrix. Then the parity torsion of the Schur complement of `a` times `ζ'` is the parity
torsion of `D` times `ζ`, up to some `ε` with `ε * ε = 1`. Read backwards, this is the identity at
the birth of the pair. -/
theorem exists_parityComplexTorsion_mul_algebraMap_eq_of_cancel_even (ha : IsUnit (D p q))
    (hp : Even (deg p)) {ζ ζ' : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)}
    (hζ : ζ' = ζ * parityMatrix ψ g deg D p q) :
    ∃ ε : Q, ε * ε = 1 ∧
      parityComplexTorsion ψ g (deg ∘ Subtype.val) (D.cancelPair p q) hg hψ
          (mem_gradeBy_cancelPair hD) (cancelPair_mul_self_eq_zero hDD ha) Q *
          algebraMap _ Q ζ' =
        ε * (parityComplexTorsion ψ g deg D hg hψ hD hDD Q * algebraMap _ Q ζ) := by
  obtain ⟨ε, hε, h⟩ := exists_parityComplexTorsion_eq_of_cancel_even hg hψ hD hDD Q ha hp
  refine ⟨ε, hε, ?_⟩
  rw [h, hζ, _root_.map_mul]
  grind

variable [Algebra ℚ R] {κ ι' J : Type*} [Fintype J] {A : J → ψ.ker} {β : J → ℤ}
  {γ : κ → ψ.ker} {x : ι' → ℕ → J}

/-- **Torsion times zeta function at the death of a pair joined by `1 + b`, odd case.** Let the
entry `D p q` be a unit, with `p` of odd degree, read in the kernel of `ψ` as `1 + b` for
`b = ∑ⱼ β j e^(A j)`, with letters `j` of positive period. Let `γ` be a family of orbits, with
signs `σ`, and add to it the primitive closed words in the letters, represented by the `x i`, the
`k`-fold iterate of a word `w` of length `d` signed by `(∏_{m < d} -β (w m)) ^ k`. Then the parity
torsion of the Schur complement of `D p q` times the zeta function of the enlarged family is the
parity torsion of `D` times the zeta function of `γ`, up to some `ε` with `ε * ε = 1`. -/
theorem exists_parityComplexTorsion_mul_orbitZeta_eq_of_cancel_odd (ha : IsUnit (D p q))
    (hp : Odd (deg p)) (hb : parityMatrix ψ g deg D p q = 1 + ∑ j, single (A j) (β j : R))
    (hpos : ∀ i, 0 < N (γ i)) (hfin : Tendsto (fun i ↦ N (γ i)) cofinite atTop)
    (hx : ∀ i, x i ∈ periodicPts (shift (1 : ℕ)))
    (hrep : ∀ y ∈ periodicPts (shift (1 : ℕ)), ∃! i, ∃ j, (shift (1 : ℕ))^[j] (x i) = y)
    (hA : ∀ j, 0 < N (A j)) (σ : κ → ℕ → ℤ) :
    ∃ ε : Q, ε * ε = 1 ∧
      parityComplexTorsion ψ g (deg ∘ Subtype.val) (D.cancelPair p q) hg hψ
          (mem_gradeBy_cancelPair hD) (cancelPair_mul_self_eq_zero hDD ha) Q *
          algebraMap _ Q (orbitZeta R (N.comp ψ.ker.subtype)
            (Sum.elim γ fun i ↦ ∑ m ∈ range (minimalPeriod (shift (1 : ℕ)) (x i)), A (x i m))
            (Sum.elim σ fun i k ↦
              (∏ m ∈ range (minimalPeriod (shift (1 : ℕ)) (x i)), -β (x i m)) ^ k)) =
        ε * (parityComplexTorsion ψ g deg D hg hψ hD hDD Q *
          algebraMap _ Q (orbitZeta R (N.comp ψ.ker.subtype) γ σ)) := by
  refine exists_parityComplexTorsion_mul_algebraMap_eq_of_cancel_odd hg hψ hD hDD Q ha hp ?_
  rw [hb]
  exact orbitZeta_sumElim_shift_mul_one_add R (by simpa using hpos) (by simpa using hfin) hx
    hrep (by simpa using hA) β σ

/-- **Torsion times zeta function at the death of a pair joined by `1 + b`, even case.** Let the
entry `D p q` be a unit, with `p` of even degree, read in the kernel of `ψ` as `1 + b` for
`b = ∑ⱼ β j e^(A j)`, with letters `j` of positive period. Let `γ` be a family of orbits, with
signs `σ`, and add to it the primitive closed words in the letters, represented by the `x i`, the
`k`-fold iterate of a word `w` of length `d` signed by `-(∏_{m < d} -β (w m)) ^ k`. Then the
parity torsion of the Schur complement of `D p q` times the zeta function of the enlarged family is
the parity torsion of `D` times the zeta function of `γ`, up to some `ε` with `ε * ε = 1`. -/
theorem exists_parityComplexTorsion_mul_orbitZeta_eq_of_cancel_even (ha : IsUnit (D p q))
    (hp : Even (deg p)) (hb : parityMatrix ψ g deg D p q = 1 + ∑ j, single (A j) (β j : R))
    (hpos : ∀ i, 0 < N (γ i)) (hfin : Tendsto (fun i ↦ N (γ i)) cofinite atTop)
    (hx : ∀ i, x i ∈ periodicPts (shift (1 : ℕ)))
    (hrep : ∀ y ∈ periodicPts (shift (1 : ℕ)), ∃! i, ∃ j, (shift (1 : ℕ))^[j] (x i) = y)
    (hA : ∀ j, 0 < N (A j)) (σ : κ → ℕ → ℤ) :
    ∃ ε : Q, ε * ε = 1 ∧
      parityComplexTorsion ψ g (deg ∘ Subtype.val) (D.cancelPair p q) hg hψ
          (mem_gradeBy_cancelPair hD) (cancelPair_mul_self_eq_zero hDD ha) Q *
          algebraMap _ Q (orbitZeta R (N.comp ψ.ker.subtype)
            (Sum.elim γ fun i ↦ ∑ m ∈ range (minimalPeriod (shift (1 : ℕ)) (x i)), A (x i m))
            (Sum.elim σ fun i k ↦
              -(∏ m ∈ range (minimalPeriod (shift (1 : ℕ)) (x i)), -β (x i m)) ^ k)) =
        ε * (parityComplexTorsion ψ g deg D hg hψ hD hDD Q *
          algebraMap _ Q (orbitZeta R (N.comp ψ.ker.subtype) γ σ)) := by
  refine exists_parityComplexTorsion_mul_algebraMap_eq_of_cancel_even hg hψ hD hDD Q ha hp ?_
  rw [hb]
  exact orbitZeta_sumElim_shift_neg_eq_mul_one_add R (by simpa using hpos) (by simpa using hfin)
    hx hrep (by simpa using hA) β σ

end Torsion

end TauCeti.NovikovSeries
