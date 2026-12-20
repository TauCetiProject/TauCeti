/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Extension.Presentation.Basic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.Data.Set.Card
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
import TauCeti.RingTheory.KrullDimension.Fiber
import TauCeti.RingTheory.KrullDimension.Polynomial

/-!
# Dimension of finitely presented algebras

Let `A = k[x₁, …, x_m] ⧸ (f₁, …, f_c)` be a finitely presented algebra over a field `k`. Every
maximal ideal of `k[x₁, …, x_m]` has height `m`, and by Krull's height theorem cutting by the `c`
relations lowers the height by at most `c`. So every maximal ideal of `A` has height at least
`m - c`: each closed point of `Spec A` has local dimension at least the number of generators minus
the number of relations.

If moreover `dim A ≤ m - c`, so that `A` is a global complete intersection over `k`, then every
nonzero localization `A[1/g]` still has dimension `m - c`. Indeed `A` is Jacobson, so some maximal
ideal avoids `g`, and its height is preserved by the localization. This is the algebraic input for
the stability of relative global complete intersections, and hence of standard syntomic algebras,
under localization on the source.

The same height bound gives the affine form of the dimension of a hypersurface section: in the
spectrum of a finitely generated algebra over a field, an irreducible closed subset `Z` and an
element `a` with `Z ∩ V(a)` nonempty satisfy `dim Z ≤ dim (Z ∩ V(a)) + 1`. Indeed `Z = V(P)` for a
prime `P`, and a minimal prime over the image of `a` in `A ⧸ P` has height at most one.

Such an `A` is moreover equidimensional: for every minimal prime `Q`, the quotient `A ⧸ Q` has
dimension `m - c`. Choose `g ∉ Q` lying in every other minimal prime. Then every prime of `A[1/g]`
contains `Q`, so `dim A[1/g] ≤ dim (A ⧸ Q)`, while `A[1/g]` is nonzero and so has dimension `m - c`.

The bound for the height holds over each Noetherian ring `R`: a maximal ideal `q` of an algebra with
`m` generators and `c` relations satisfies `ht (q ∩ R) + m ≤ ht q + c`. If the fibre over `q ∩ R`
has dimension at most `m - c`, then `ht q = ht (q ∩ R) + (m - c)`.

## Main results

* `TauCeti.topologicalKrullDim_le_topologicalKrullDim_inter_zeroLocus_singleton_add_one`: in the
  spectrum of a finitely generated algebra over a field, one equation lowers the dimension of an
  irreducible closed subset that it meets by at most one.
* `Algebra.Presentation.height_under_ring_of_isMaximal`: the height of the contraction of a maximal
  ideal to the polynomial ring.
* `Algebra.Presentation.height_under_add_natCard_le_height_add_natCard_of_isMaximal`: the bound for
  the height of a maximal ideal over a Noetherian ring.
* `Algebra.Presentation.height_eq_height_under_add_of_isMaximal`: the height of a maximal ideal if
  the fibre has the expected dimension.
* `Algebra.Presentation.dimension_le_height_of_isMaximal`: every maximal ideal of a finitely
  presented algebra over a field has height at least the dimension `m - c` of the presentation.
* `Algebra.Presentation.ringKrullDim_eq_of_isLocalization_away`: if `dim A ≤ m - c`, every nonzero
  localization `A[1/g]` has Krull dimension `m - c`.
* `Algebra.Presentation.ringKrullDim_quotient_of_mem_minimalPrimes` and
  `Algebra.Presentation.isPureDimensional_primeSpectrum`: if `dim A ≤ m - c`, every irreducible
  component of `Spec A` has dimension `m - c`.

## References

* The Stacks Project, Commutative Algebra, Section *Syntomic morphisms*: global complete
  intersections over a field, and the stability of relative global complete intersections under
  localization `S → S_g`.
-/

public section

namespace TauCeti

/-- In an irreducible affine scheme of finite type over a field, each component cut out by
a finite family of equations has dimension at least the ambient dimension minus the number
of equations. -/
theorem ringKrullDim_le_ringKrullDim_quotient_add_of_mem_minimalPrimes_span_range
    (K : Type*) [Field K] {A ι : Type*} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [IrreducibleSpace (PrimeSpectrum A)] [Finite ι] {g : ι → A} {P : Ideal A}
    (hP : P ∈ (Ideal.span (Set.range g)).minimalPrimes) :
    ringKrullDim A ≤ ringKrullDim (A ⧸ P) + ↑(Nat.card ι) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : P.IsPrime := hP.1.1
  have hheight : P.height ≤ ↑(Nat.card ι) := by
    have h := (Ideal.height_le_encard_of_mem_minimalPrimes_span hP).trans (Set.encard_range_le _)
    simpa only [ENat.card_eq_coe_natCard] using h
  rw [← Ideal.height_add_ringKrullDim_quotient_of_finiteType K P, add_comm]
  exact add_le_add le_rfl (by exact_mod_cast hheight)

/-- Each component of the common zero locus of a finite family of polynomials over a field
has dimension at least the number of variables minus the number of equations. -/
theorem natCard_le_ringKrullDim_quotient_add_of_mem_minimalPrimes_span_range
    {K σ ι : Type*} [Field K] [Finite σ] [Finite ι] {g : ι → MvPolynomial σ K}
    {P : Ideal (MvPolynomial σ K)} (hP : P ∈ (Ideal.span (Set.range g)).minimalPrimes) :
    ↑(Nat.card σ) ≤ ringKrullDim (MvPolynomial σ K ⧸ P) + ↑(Nat.card ι) := by
  simpa only [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add] using
    ringKrullDim_le_ringKrullDim_quotient_add_of_mem_minimalPrimes_span_range K hP

open PrimeSpectrum Topology in
/-- **Krull's principal ideal theorem for closed subsets.** In the spectrum of a finitely
generated algebra over a field, cutting an irreducible closed subset `Z` by one equation `a = 0`
lowers its dimension by at most one, provided the cut `Z ∩ V(a)` is nonempty. -/
theorem topologicalKrullDim_le_topologicalKrullDim_inter_zeroLocus_singleton_add_one
    (K : Type*) [Field K] {A : Type*} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {Z : Set (PrimeSpectrum A)} (hZ : IsIrreducible Z) (hZc : IsClosed Z) (a : A)
    (hne : (Z ∩ zeroLocus {a}).Nonempty) :
    topologicalKrullDim Z ≤ topologicalKrullDim ↥(Z ∩ zeroLocus {a}) + 1 := by
  -- `Z` is `V(P)` for a prime `P`. In the domain `A ⧸ P`, a minimal prime `q` over the image `b`
  -- of `a` has height at most one, so `dim (A ⧸ P) ≤ dim ((A ⧸ P) ⧸ q) + 1`, and `V(q)` embeds
  -- into `Z ∩ V(a)`.
  set P := vanishingIdeal Z
  have : P.IsPrime := isIrreducible_iff_vanishingIdeal_isPrime.mp hZ
  have hZP : zeroLocus (P : Set A) = Z := by
    rw [zeroLocus_vanishingIdeal_eq_closure, hZc.closure_eq]
  set b := Ideal.Quotient.mk P a
  obtain ⟨x, hxZ, hxa⟩ := hne
  have hPx : P ≤ x.asIdeal := (hZP ▸ hxZ : x ∈ zeroLocus (P : Set A))
  have : (x.asIdeal.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime hPx
  obtain ⟨q, hq, -⟩ := Ideal.exists_minimalPrimes_le
    (I := Ideal.span {b}) (J := x.asIdeal.map (Ideal.Quotient.mk P))
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ (hxa rfl)))
  have : q.IsPrime := hq.1.1
  calc topologicalKrullDim Z = ringKrullDim (A ⧸ P) := by
        rw [← hZP, Ideal.topologicalKrullDim_zeroLocus]
    _ ≤ ringKrullDim ((A ⧸ P) ⧸ q) + 1 := by
        simpa using ringKrullDim_le_ringKrullDim_quotient_add_of_mem_minimalPrimes_span_range K
          (g := fun _ : Unit ↦ b) (by simpa using hq)
    _ ≤ topologicalKrullDim ↥(Z ∩ zeroLocus {a}) + 1 := by
        gcongr
        rw [← Ideal.topologicalKrullDim_zeroLocus]
        refine ((isClosedEmbedding_comap_of_surjective _ _
          Ideal.Quotient.mk_surjective).isEmbedding.comp
            IsEmbedding.subtypeVal).isInducing.codRestrict
              (s := Z ∩ zeroLocus {a}) (fun y ↦ ⟨?_, ?_⟩) |>.topologicalKrullDim_le
        · rw [← hZP]
          intro c hc
          simp [Ideal.Quotient.eq_zero_iff_mem.mpr hc]
        · rintro _ rfl
          exact y.property (hq.1.2 (Ideal.mem_span_singleton_self b))

end TauCeti

namespace Algebra.Presentation

section IsNoetherianRing

variable {R A : Type*} [CommRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A]
  {ι σ : Type*} [Finite ι] [Finite σ] (P : Presentation R A ι σ)

include P

omit [Finite σ] in
/-- Let `A` be presented over a Noetherian ring `R` by `m` generators. The contraction of a maximal
ideal `q` of `A` to the polynomial ring has height `ht (q ∩ R) + m`. -/
theorem height_under_ring_of_isMaximal (q : Ideal A) [q.IsMaximal] :
    (q.under P.Ring).height = (q.under R).height + Nat.card ι := by
  have : (q.under P.Ring).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ P.algebraMap_surjective
  have : (q.under P.Ring).LiesOver (q.under R) := ⟨(Ideal.under_under (B := P.Ring) q).symm⟩
  exact MvPolynomial.height_eq_height_add_natCard (q.under R) (q.under P.Ring)

/-- Let `A` be presented over a Noetherian ring `R` by `m` generators and `c` relations. Each
maximal ideal `q` of `A` satisfies `ht (q ∩ R) + m ≤ ht q + c`. -/
theorem height_under_add_natCard_le_height_add_natCard_of_isMaximal (q : Ideal A) [q.IsMaximal] :
    (q.under R).height + Nat.card ι ≤ q.height + Nat.card σ := by
  have hφ := P.algebraMap_surjective
  let φ := algebraMap P.Ring A
  let Q := q.under P.Ring
  have : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective φ hφ
  -- Cutting by the `c` relations lowers the height by at most `c` (Krull's height theorem).
  have hQ : Q.height ≤ (Q.map (Ideal.Quotient.mk (RingHom.ker φ))).height + Nat.card σ := by
    have hle : Set.range P.relation ⊆ Q := by
      rintro _ ⟨i, rfl⟩
      simp [Q, Generators.algebraMap_apply]
    have h := Ideal.height_le_height_add_encard_of_subset _ hle
    rw [P.span_range_relation_eq_ker] at h
    refine h.trans (add_le_add le_rfl ?_)
    rw [← Set.image_univ]
    exact (Set.encard_image_le _ _).trans (by simp [Set.encard_univ, ENat.card_eq_coe_natCard])
  -- The image of `Q` in `R[x₁, …, x_m] ⧸ ker φ ≅ A` is `q`.
  have hq : (Q.map (Ideal.Quotient.mk (RingHom.ker φ))).height = q.height := by
    let e := RingHom.quotientKerEquivOfSurjective hφ
    have he : (e : _ →+* A).comp (Ideal.Quotient.mk (RingHom.ker φ)) = φ :=
      RingHom.ext fun x ↦ RingHom.quotientKerEquivOfSurjective_apply_mk hφ x
    rw [← e.height_map, Ideal.map_map, he, Ideal.map_comap_of_surjective φ hφ]
  rwa [hq, P.height_under_ring_of_isMaximal q] at hQ

/-- Let `A` be presented over a Noetherian ring `R` by `n + c` generators and `c` relations. Let `q`
be a maximal ideal of `A` such that the fibre of `A` over `q ∩ R` has dimension at most `n`. Then
the height of `q` is the height of `q ∩ R` plus `n`. -/
theorem height_eq_height_under_add_of_isMaximal {n : ℕ} (hP : Nat.card ι = n + Nat.card σ)
    (q : Ideal A) [q.IsMaximal] (hfib : ringKrullDim ((q.under R).Fiber A) ≤ n) :
    q.height = (q.under R).height + n := by
  have := P.finitePresentation_of_isFinite
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  refine le_antisymm ?_ ?_
  · have h := (Ideal.height_le_height_add_ringKrullDim_fiber (q.under R) q).trans
      (add_le_add_right hfib _)
    exact_mod_cast h
  · have h := P.height_under_add_natCard_le_height_add_natCard_of_isMaximal q
    rw [hP, Nat.cast_add, ← add_assoc] at h
    exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp h

end IsNoetherianRing

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
variable {ι σ : Type*} [Finite ι] [Finite σ] (P : Presentation k A ι σ)

/-- Every maximal ideal of an algebra over a field with a finite presentation by `m` generators and
`c` relations has height at least `m - c`, the dimension of the presentation. -/
theorem dimension_le_height_of_isMaximal (m : Ideal A) [m.IsMaximal] :
    (P.dimension : ℕ∞) ≤ m.height := by
  have hM := P.height_under_add_natCard_le_height_add_natCard_of_isMaximal m
  rw [(m.under k).eq_bot_of_prime, Ideal.height_bot, zero_add] at hM
  -- Conclude by arithmetic in `ℕ∞`.
  rcases eq_or_ne m.height ⊤ with h | h
  · simp [h]
  · lift m.height to ℕ using h with d
    norm_cast at hM ⊢
    simp only [dimension]
    omega

/-- Let `A` be an algebra over a field with a finite presentation by `m` generators and `c`
relations, such that `dim A ≤ m - c`. Then every nonzero localization `A[1/g]` has Krull dimension
exactly `m - c`. -/
theorem ringKrullDim_eq_of_isLocalization_away (hA : ringKrullDim A ≤ P.dimension) (g : A)
    (B : Type*) [CommRing B] [Algebra A B] [IsLocalization.Away g B] [Nontrivial B] :
    ringKrullDim B = P.dimension := by
  have := P.finitePresentation_of_isFinite
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  refine le_antisymm (le_trans ?_ hA) ?_
  · -- The spectrum of `B` embeds into that of `A`, compatibly with the order.
    have hmono : Monotone (PrimeSpectrum.comap (algebraMap A B)) := fun _ _ h ↦ Ideal.comap_mono h
    exact Order.krullDim_le_of_strictMono _
      (hmono.strictMono_of_injective (PrimeSpectrum.localization_comap_injective B (.powers g)))
  · -- As `B ≠ 0`, the element `g` is not nilpotent; since `A` is Jacobson, some maximal ideal `m`
    -- avoids `g`, and `m B` is a prime of `B` of the same height as `m`.
    have hg : g ∉ (⊥ : Ideal A).jacobson := by
      rw [← Ideal.radical_eq_jacobson]
      rintro ⟨n, hn⟩
      have h := (IsLocalization.Away.algebraMap_isUnit (S := B) g).pow n
      rw [← map_pow, Ideal.mem_bot.mp hn, map_zero, isUnit_zero_iff] at h
      exact zero_ne_one h
    obtain ⟨m, ⟨-, hm⟩, hgm⟩ : ∃ m : Ideal A, (⊥ ≤ m ∧ m.IsMaximal) ∧ g ∉ m := by
      simpa [Ideal.jacobson, Ideal.mem_sInf] using hg
    have hdisj : Disjoint (Submonoid.powers g : Set A) m :=
      (Ideal.disjoint_powers_iff_notMem g hm.isPrime.isRadical).mpr hgm
    have : (m.map (algebraMap A B)).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint _ B m hm.isPrime hdisj
    calc (P.dimension : WithBot ℕ∞) ≤ m.height := by
          exact_mod_cast P.dimension_le_height_of_isMaximal m
      _ = (m.map (algebraMap A B)).height := by
        rw [IsLocalization.height_map_of_disjoint (.powers g) m hdisj]
      _ ≤ ringKrullDim B := Ideal.height_le_ringKrullDim_of_isPrime

/-- Let `A` be an algebra over a field with a finite presentation by `m` generators and `c`
relations, such that `dim A ≤ m - c`. Then for every minimal prime `Q` of `A`, the quotient `A ⧸ Q`
has Krull dimension exactly `m - c`. -/
theorem ringKrullDim_quotient_of_mem_minimalPrimes (hA : ringKrullDim A ≤ P.dimension)
    {Q : Ideal A} (hQ : Q ∈ minimalPrimes A) : ringKrullDim (A ⧸ Q) = P.dimension := by
  have := P.finitePresentation_of_isFinite
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hQp : Q.IsPrime := hQ.1.1
  refine le_antisymm ((ringKrullDim_quotient_le Q).trans hA) ?_
  -- Some `g ∉ Q` lies in every other minimal prime, so every prime of `A[1/g]` contains `Q`.
  obtain ⟨g, hgQ, hg⟩ := (⊥ : Ideal A).exists_notMem_forall_le_of_mem_minimalPrimes
    (minimalPrimes.finite_of_isNoetherianRing A) hQ
  let B := Localization.Away g
  have hdisj : Disjoint (Submonoid.powers g : Set A) Q :=
    (Ideal.disjoint_powers_iff_notMem g hQp.isRadical).mpr hgQ
  have hQB : (Q.map (algebraMap A B)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint _ B Q hQp hdisj
  have : Nontrivial B := by
    obtain _ | _ := subsingleton_or_nontrivial B
    · exact absurd (Subsingleton.elim _ _) hQB.ne_top
    · assumption
  rw [← P.ringKrullDim_eq_of_isLocalization_away hA g B, ringKrullDim_quotient]
  -- Contracting primes of `A[1/g]` is a strictly monotone map into `V(Q)`.
  have hmono : Monotone (PrimeSpectrum.comap (algebraMap A B)) := fun _ _ h ↦ Ideal.comap_mono h
  refine Order.krullDim_le_of_strictMono
    (fun q ↦ ⟨PrimeSpectrum.comap (algebraMap A B) q, hg _ inferInstance bot_le fun h ↦ ?_⟩)
    fun _ _ h ↦ hmono.strictMono_of_injective
      (PrimeSpectrum.localization_comap_injective B (.powers g)) h
  -- The image of `g` is a unit of `A[1/g]`, so it lies in no prime.
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit g))

/-- Let `A` be an algebra over a field with a finite presentation by `m` generators and `c`
relations, such that `dim A ≤ m - c`. Then `Spec A` is pure-dimensional of dimension `m - c`. -/
theorem isPureDimensional_primeSpectrum (hA : ringKrullDim A ≤ P.dimension) :
    TauCeti.IsPureDimensional P.dimension (PrimeSpectrum A) :=
  TauCeti.isPureDimensional_primeSpectrum_iff.mpr fun _ hQ ↦
    P.ringKrullDim_quotient_of_mem_minimalPrimes hA hQ

end Algebra.Presentation
