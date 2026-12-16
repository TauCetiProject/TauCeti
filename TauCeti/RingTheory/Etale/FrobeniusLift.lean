/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.DeltaRing.Basic
public import Mathlib.RingTheory.Etale.Basic

import TauCeti.Algebra.CharP.Frobenius.PowRingHom
import TauCeti.RingTheory.DeltaRing.RankOne
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Smooth.AdicCompletion
import TauCeti.RingTheory.Unramified.AdicCompletion

/-!
# The Frobenius of the completion of an étale algebra

Let `p` be a prime and `A` a ring with a Frobenius lift `ψ`: a ring endomorphism with
`ψ a ≡ a ^ p` modulo `p` for every `a`, such as the identity of `ℤ`. Let `R` be a formally étale
`A`-algebra and `R̂` its `p`-adic completion. Then `ψ` extends to exactly one Frobenius lift of
`R̂`, the *completed étale Frobenius*
(`TauCeti.DeltaRing.IsFrobeniusLift.completedEtaleFrobenius`).

The completion is necessary. For `A = ℤ[t]`, `ψ t = t ^ p` and `R = A[1 / (1 - t)]`, the extension
sends `1 / (1 - t)` to `1 / (1 - t ^ p)`, which lies in `R̂` but not in `R`. The map
`x ↦ x ^ p` itself is not the Frobenius: it is additive only modulo `p`.

Formal smoothness of `R` suffices for the existence of an extension
(`TauCeti.DeltaRing.IsFrobeniusLift.exists_adicCompletion`), but not for its uniqueness: on `ℤ[t]`,
both `t ↦ t ^ p` and `t ↦ t ^ p + p` define Frobenius lifts extending the identity of `ℤ`.

The completed étale Frobenius is natural: a ring homomorphism from `R̂` to a `p`-adically separated
ring with a Frobenius lift intertwines the two Frobenius maps as soon as it does so on `A`
(`TauCeti.DeltaRing.IsFrobeniusLift.semiconj_completedEtaleFrobenius`).

## Main definitions

* `TauCeti.DeltaRing.IsFrobeniusLift.completedEtaleFrobenius`: the Frobenius lift of the `p`-adic
  completion of a formally étale `A`-algebra which extends a given Frobenius lift of `A`.

## Main results

* `TauCeti.DeltaRing.isFrobeniusLift_adicCompletion_iff`: being a Frobenius lift of the `p`-adic
  completion of a ring can be checked on the ring.
* `TauCeti.DeltaRing.IsFrobeniusLift.exists_adicCompletion`: a Frobenius lift of `A` extends to a
  Frobenius lift of the `p`-adic completion of a formally smooth `A`-algebra.
* `TauCeti.DeltaRing.IsFrobeniusLift.semiconj_of_formallyUnramified`: naturality of Frobenius lifts
  on formally unramified algebras.
* `TauCeti.DeltaRing.IsFrobeniusLift.isFrobeniusLift_completedEtaleFrobenius`,
  `TauCeti.DeltaRing.IsFrobeniusLift.completedEtaleFrobenius_algebraMap`,
  `TauCeti.DeltaRing.IsFrobeniusLift.eq_completedEtaleFrobenius`: the completed étale Frobenius is
  the unique Frobenius lift extending the one of `A`.
* `TauCeti.DeltaRing.IsFrobeniusLift.semiconj_completedEtaleFrobenius`,
  `TauCeti.DeltaRing.IsFrobeniusLift.semiconj_completedEtaleFrobenius_of_semiconj`: naturality, for
  maps to a ring with a Frobenius lift and for maps of pairs `(A, R) → (A', R')`.
* `TauCeti.DeltaRing.IsFrobeniusLift.eq_completedEtaleFrobenius_pow`: the `n`-th iterate is the
  unique endomorphism which extends `ψ ^ n` and lifts the `p ^ n`-th power map.
* `TauCeti.DeltaRing.IsFrobeniusLift.completedEtaleFrobenius_algebraMap_of_isFrobeniusLift`: if `R`
  itself has a Frobenius lift extending that of `A`, the completed étale Frobenius extends it.
* `TauCeti.DeltaRing.IsFrobeniusLift.completedEtaleFrobenius_algebraMap_of_pow_eq_one`: it sends
  a root of unity `ζ` of `R` of order prime to `p` to `ζ ^ p`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782, §2.7.
* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, §5.2, for `A = ℤ`.
* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Lemma 2.18, for the corresponding statement on `δ`-structures.
-/

public section

open Function Ideal

namespace TauCeti.DeltaRing

variable {p : ℕ} {A R S : Type*} [CommRing A] [CommRing R] [Algebra A R] [CommRing S] {ψ : A →+* A}

/-- A ring endomorphism of the `p`-adic completion of `R` is a Frobenius lift if it lifts the `p`-th
power map modulo `p` on the image of `R`. -/
theorem isFrobeniusLift_adicCompletion_iff
    {φ : AdicCompletion (span {(p : R)}) R →+* AdicCompletion (span {(p : R)}) R} :
    IsFrobeniusLift p φ ↔ ∀ x : R, (p : AdicCompletion (span {(p : R)}) R) ∣
      φ (algebraMap R _ x) - algebraMap R _ x ^ p := by
  refine ⟨fun h x ↦ h.dvd_sub_pow _, fun h ↦ ⟨fun x ↦ ?_⟩⟩
  -- `x` is congruent modulo `p` to the image of some `r : R`.
  obtain ⟨r, hr⟩ :=
    AdicCompletion.exists_sub_algebraMap_mem_map_pow (Submodule.fg_span_singleton _) 1 x
  rw [pow_one, map_span_natCast, mem_span_singleton] at hr
  have h₁ : (p : AdicCompletion (span {(p : R)}) R) ∣ φ x - φ (algebraMap R _ r) := by
    simpa using map_dvd φ hr
  have h₂ := hr.trans (sub_dvd_pow_sub_pow x (algebraMap R _ r) p)
  convert dvd_sub (dvd_add h₁ (h r)) h₂ using 1
  ring

namespace IsFrobeniusLift

/-- A Frobenius lift `ψ` of `A` extends to a Frobenius lift of the `p`-adic completion of every
formally smooth `A`-algebra `R`. -/
theorem exists_adicCompletion [hp : Fact p.Prime] [Algebra.FormallySmooth A R]
    (hψ : IsFrobeniusLift p ψ) :
    ∃ φ : AdicCompletion (span {(p : R)}) R →+* AdicCompletion (span {(p : R)}) R,
      φ.comp (algebraMap A _) = (algebraMap A _).comp ψ ∧ IsFrobeniusLift p φ := by
  set T := AdicCompletion (span {(p : R)}) R
  have hp0 : (p : T ⧸ span {(p : T)}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
    exact mem_span_singleton_self _
  -- On `A`, the `p`-th power map modulo `p` is the reduction of `ψ`.
  have hψT (a : A) : Ideal.Quotient.mk (span {(p : T)}) (algebraMap A T a) ^ p =
      Ideal.Quotient.mk _ (algebraMap A T (ψ a)) := by
    rw [← map_pow, eq_comm, Ideal.Quotient.eq, mem_span_singleton]
    simpa using map_dvd (algebraMap A T) (hψ.dvd_sub_pow a)
  -- Lift the `p`-th power map `R → R̂ ⧸ p`.
  obtain ⟨φ, hφA, hφ⟩ := Algebra.FormallySmooth.exists_adicCompletion_ringHom_lift
    (J := span {(p : R)}) (s := (algebraMap A T).comp ψ)
    (g := (powRingHom _ p hp0).comp ((Ideal.Quotient.mk (span {(p : T)})).comp (algebraMap R T)))
    (RingHom.ext fun a ↦ by
      simpa only [RingHom.comp_apply, powRingHom_apply, ← IsScalarTower.algebraMap_apply]
        using hψT a)
    (by simp [hp0])
  refine ⟨φ, hφA, isFrobeniusLift_adicCompletion_iff.mpr fun x ↦ ?_⟩
  have hx := hφ x
  simp only [RingHom.comp_apply, powRingHom_apply, ← map_pow] at hx
  exact mem_span_singleton.mp (Ideal.Quotient.eq.mp hx)

/-- **Naturality of Frobenius lifts on formally unramified algebras.** Let `τ` be a Frobenius lift
of a formally unramified `A`-algebra `R` and `σ` a Frobenius lift of a `p`-adically separated ring
`S`. A ring homomorphism `g : R →+* S` with `g ∘ τ = σ ∘ g` on `A` satisfies `g ∘ τ = σ ∘ g`. -/
theorem semiconj_of_formallyUnramified [Algebra.FormallyUnramified A R]
    [IsHausdorff (span {(p : S)}) S] {τ : R →+* R} (hτ : IsFrobeniusLift p τ) {σ : S →+* S}
    (hσ : IsFrobeniusLift p σ) {g : R →+* S}
    (hg : ∀ a : A, g (τ (algebraMap A R a)) = σ (g (algebraMap A R a))) : Semiconj g τ σ := by
  have key : g.comp τ = σ.comp g :=
    Algebra.FormallyUnramified.ringHom_ext (K := span {(p : S)}) (RingHom.ext hg) fun x ↦
      Ideal.Quotient.eq.mpr (mem_span_singleton.mpr (hτ.natCast_dvd_map_sub_map hσ g x))
  exact fun x ↦ congr($key x)

variable [hp : Fact p.Prime] [Algebra.FormallyEtale A R] (hψ : IsFrobeniusLift p ψ)

variable (R) in
/-- The **completed étale Frobenius**: the unique Frobenius lift of the `p`-adic completion of a
formally étale `A`-algebra `R` which extends the Frobenius lift `ψ` of `A`. -/
noncomputable def completedEtaleFrobenius :
    AdicCompletion (span {(p : R)}) R →+* AdicCompletion (span {(p : R)}) R :=
  (hψ.exists_adicCompletion (R := R)).choose

variable (R) in
/-- The completed étale Frobenius is a Frobenius lift. -/
theorem isFrobeniusLift_completedEtaleFrobenius :
    IsFrobeniusLift p (hψ.completedEtaleFrobenius R) :=
  (hψ.exists_adicCompletion (R := R)).choose_spec.2

variable (R) in
/-- The completed étale Frobenius extends the Frobenius lift `ψ` of `A`. -/
theorem completedEtaleFrobenius_comp_algebraMap :
    (hψ.completedEtaleFrobenius R).comp (algebraMap A _) = (algebraMap A _).comp ψ :=
  (hψ.exists_adicCompletion (R := R)).choose_spec.1

/-- The completed étale Frobenius extends the Frobenius lift `ψ` of `A`, on elements. -/
@[simp]
theorem completedEtaleFrobenius_algebraMap (a : A) :
    hψ.completedEtaleFrobenius R (algebraMap A _ a) = algebraMap A _ (ψ a) :=
  congr($(hψ.completedEtaleFrobenius_comp_algebraMap R) a)

/-- The completed étale Frobenius is `ψ`-semilinear. -/
theorem completedEtaleFrobenius_smul (a : A) (x : AdicCompletion (span {(p : R)}) R) :
    hψ.completedEtaleFrobenius R (a • x) = ψ a • hψ.completedEtaleFrobenius R x := by
  simp only [Algebra.smul_def, map_mul, completedEtaleFrobenius_algebraMap]

/-- **Naturality of the completed étale Frobenius.** Let `σ` be a Frobenius lift of a `p`-adically
separated ring `S`. If the restriction to `A` of a ring homomorphism `g` from the `p`-adic
completion of `R` to `S` intertwines `ψ` with `σ`, then `g` intertwines the completed étale
Frobenius with `σ`. -/
theorem semiconj_completedEtaleFrobenius [IsHausdorff (span {(p : S)}) S] {σ : S →+* S}
    (hσ : IsFrobeniusLift p σ) {g : AdicCompletion (span {(p : R)}) R →+* S}
    (hg : Semiconj (g.comp (algebraMap A _)) ψ σ) :
    Semiconj g (hψ.completedEtaleFrobenius R) σ := by
  have key : g.comp (hψ.completedEtaleFrobenius R) = σ.comp g :=
    Algebra.FormallyUnramified.adicCompletion_ringHom_ext (R := A) (K := span {(p : S)})
      (Submodule.fg_span_singleton _) (by simp) (RingHom.ext fun a ↦ by simpa using hg a) fun x ↦
        Ideal.Quotient.eq.mpr <| mem_span_singleton.mpr <|
          (hψ.isFrobeniusLift_completedEtaleFrobenius R).natCast_dvd_map_sub_map hσ g _
  exact fun x ↦ congr($key x)

/-- **Naturality of the completed étale Frobenius in pairs.** Let `f : A →+* A'` intertwine the
Frobenius lifts `ψ` and `ψ'`, and let `R'` be a formally étale `A'`-algebra. Every ring homomorphism
`g` between the `p`-adic completions of `R` and `R'` which restricts to `f` intertwines their
completed étale Frobenius maps. This applies to the map induced by a ring homomorphism `R →+* R'`
which restricts to `f`. -/
theorem semiconj_completedEtaleFrobenius_of_semiconj {A' R' : Type*} [CommRing A'] [CommRing R']
    [Algebra A' R'] [Algebra.FormallyEtale A' R'] {ψ' : A' →+* A'} (hψ' : IsFrobeniusLift p ψ')
    {f : A →+* A'} (hf : Semiconj f ψ ψ')
    {g : AdicCompletion (span {(p : R)}) R →+* AdicCompletion (span {(p : R')}) R'}
    (hg : g.comp (algebraMap A _) = (algebraMap A' _).comp f) :
    Semiconj g (hψ.completedEtaleFrobenius R) (hψ'.completedEtaleFrobenius R') := by
  refine hψ.semiconj_completedEtaleFrobenius (hψ'.isFrobeniusLift_completedEtaleFrobenius R') ?_
  rw [hg]
  intro a
  simp [hf a]

/-- **Uniqueness of the completed étale Frobenius.** Every Frobenius lift of the `p`-adic completion
of `R` which extends `ψ` is the completed étale Frobenius. -/
theorem eq_completedEtaleFrobenius
    {φ : AdicCompletion (span {(p : R)}) R →+* AdicCompletion (span {(p : R)}) R}
    (hφA : φ.comp (algebraMap A _) = (algebraMap A _).comp ψ) (hφ : IsFrobeniusLift p φ) :
    φ = hψ.completedEtaleFrobenius R :=
  RingHom.ext fun x ↦ (hψ.semiconj_completedEtaleFrobenius hφ (g := RingHom.id _)
    (fun a ↦ congr($hφA a).symm) x).symm

/-- The iterates of the completed étale Frobenius extend the iterates of `ψ`. -/
@[simp]
theorem completedEtaleFrobenius_iterate_algebraMap (n : ℕ) (a : A) :
    (hψ.completedEtaleFrobenius R)^[n] (algebraMap A _ a) = algebraMap A _ (ψ^[n] a) := by
  have h : Semiconj (algebraMap A (AdicCompletion (span {(p : R)}) R)) ψ
      (hψ.completedEtaleFrobenius R) := fun a ↦ (hψ.completedEtaleFrobenius_algebraMap a).symm
  exact (h.iterate_right n a).symm

/-- **Uniqueness of the iterates of the completed étale Frobenius.** A ring endomorphism of the
`p`-adic completion of `R` which extends `ψ ^ n` and lifts the `p ^ n`-th power map modulo `p` on
`R` is the `n`-th iterate of the completed étale Frobenius. -/
theorem eq_completedEtaleFrobenius_pow (n : ℕ)
    {χ : AdicCompletion (span {(p : R)}) R →+* AdicCompletion (span {(p : R)}) R}
    (hχA : χ.comp (algebraMap A _) = (algebraMap A _).comp (ψ ^ n))
    (hχ : ∀ x : R, (p : AdicCompletion (span {(p : R)}) R) ∣
      χ (algebraMap R _ x) - algebraMap R _ x ^ p ^ n) :
    χ = hψ.completedEtaleFrobenius R ^ n := by
  refine Algebra.FormallyUnramified.adicCompletion_ringHom_ext (R := A)
    (K := span {(p : AdicCompletion (span {(p : R)}) R)}) (Submodule.fg_span_singleton _) (by simp)
    (RingHom.ext fun a ↦ ?_) fun x ↦ ?_
  · simpa using congr($hχA a)
  · rw [(hψ.isFrobeniusLift_completedEtaleFrobenius R).mk_pow_apply, ← map_pow, Ideal.Quotient.eq,
      mem_span_singleton]
    exact hχ x

/-- If `R` has a Frobenius lift `σ` extending `ψ`, then the completed étale Frobenius extends `σ`.
For `R = A` this is `completedEtaleFrobenius_algebraMap`. -/
theorem completedEtaleFrobenius_algebraMap_of_isFrobeniusLift {σ : R →+* R}
    (hσ : IsFrobeniusLift p σ) (hσA : σ.comp (algebraMap A R) = (algebraMap A R).comp ψ) (x : R) :
    hψ.completedEtaleFrobenius R (algebraMap R _ x) = algebraMap R _ (σ x) := by
  refine (hσ.semiconj_of_formallyUnramified (A := A)
    (hψ.isFrobeniusLift_completedEtaleFrobenius R) (g := algebraMap R _) (fun a ↦ ?_) x).symm
  rw [← IsScalarTower.algebraMap_apply, completedEtaleFrobenius_algebraMap,
    IsScalarTower.algebraMap_apply A R]
  exact congr(algebraMap R _ ($hσA a))

/-- The completed étale Frobenius sends a root of unity `ζ` of `R` of order prime to `p` to
`ζ ^ p`. -/
theorem completedEtaleFrobenius_algebraMap_of_pow_eq_one {n : ℕ} (hn : n.Coprime p) {ζ : R}
    (hζ : ζ ^ n = 1) :
    hψ.completedEtaleFrobenius R (algebraMap R _ ζ) = algebraMap R _ (ζ ^ p) := by
  rw [map_pow]
  exact (hψ.isFrobeniusLift_completedEtaleFrobenius R).apply_eq_pow_of_pow_eq_one hn
    (by rw [← map_pow, hζ, map_one])

end IsFrobeniusLift

end TauCeti.DeltaRing
