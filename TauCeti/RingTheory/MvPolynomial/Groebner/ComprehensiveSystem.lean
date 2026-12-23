/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Localization
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
public import TauCeti.RingTheory.MvPolynomial.Quotient.Fiber
public import TauCeti.RingTheory.Spectrum.Prime.BasicCondition
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
# Comprehensive Gröbner systems

Let `A` be a commutative ring and `I` an ideal of `A[σ]`. Specializing the parameters to the
residue field `κ(p)` of a prime `p` of `A` gives the fibre ideal `Iₚ` of `κ(p)[σ]`
(`Ideal.fiberIdeal`). A *branch* of a parametric Gröbner system for `I` is a basic condition
`V(a) ∩ D(s)` on `Spec A` together with a finite subset `G` of `I` whose image in `κ(p)[σ]` is a
Gröbner basis of `Iₚ` at every prime `p` of the condition. A finite family of branches whose
conditions cover `Spec A` is a *comprehensive Gröbner system*: it describes Gröbner bases of all
the fibres of `I` at once, even though their leading monomials, and even the number of their
elements, change with the parameters.

The main theorem is that a comprehensive Gröbner system with pairwise disjoint conditions exists
when `A` is Noetherian and `σ` is finite. Each of its branches moreover comes from a reduced monic
Gröbner basis `H` of the extension of `I` to the coordinate ring `(A ⧸ a)[1/s]` of its condition:
the image of `G` there is `{s * h | h ∈ H}` (`TauCeti.BasicCondition.IsChartNumerators`). So
every fibre of the branch has the same standard monomials, equivalently the same leading
exponents, and the image of each polynomial of the branch has a leading exponent independent of
the fibre.

The construction is Noetherian induction on the closed subset `V(a)` of `Spec A` still to be
covered. Choose a minimal prime `p` over `a` and an element `f ∉ p` lying in all the other minimal
primes over `a`, so that `V(a) ∩ D(f) = V(p) ∩ D(f)`. Over the domain `A ⧸ p` the reduced
Gröbner basis of the generic fibre spreads out to `(A ⧸ p)[1/s₀]` for some `s₀ ≠ 0`
(`MonomialOrder.exists_isReducedGroebnerBasis_away`). This gives a branch on `V(p) ∩ D(s)` with
`s = s₀ f`, and it remains to cover `V(a) ∩ V(s)`, a strictly smaller closed subset.

## Main definitions

* `TauCeti.BasicCondition.IsChartNumerators`: the polynomials `G` over `A` are, up to the
  inequation `s` of the condition, the images of a reduced monic Gröbner basis of the extension
  of `I` to the coordinate ring of the condition.
* `TauCeti.GroebnerSystemBranch`: a basic condition together with a finite subset of `I` that
  specializes to a Gröbner basis of the fibre ideal at every prime of the condition.
* `TauCeti.GroebnerSystemBranch.restrict`, `TauCeti.GroebnerSystemBranch.inf`,
  `TauCeti.GroebnerSystemBranch.radical`: restriction to a subcondition, the common refinement
  of two branches, and the replacement of the equations by their radical.

## Main statements

* `TauCeti.BasicCondition.IsChartNumerators.isGroebnerBasis_fiberIdeal`,
  `TauCeti.BasicCondition.IsChartNumerators.standardMonomials_fiberIdeal` and
  `TauCeti.BasicCondition.IsChartNumerators.degree_map_residueField`: numerators of a reduced
  basis on the chart specialize to a Gröbner basis at every prime of the condition, with standard
  monomials and leading exponents that do not depend on the prime.
* `TauCeti.BasicCondition.exists_isChartNumerators`: every prime `p` lies on a condition
  `V(p) ∩ D(s)` carrying numerators of a reduced basis.
* `TauCeti.GroebnerSystemBranch.exists_mem_carrier_condition_inf` and
  `TauCeti.GroebnerSystemBranch.pairwise_disjoint_carrier_condition_inf`: the common refinement
  of two comprehensive (respectively disjoint) families of branches is comprehensive
  (respectively disjoint).
* `TauCeti.GroebnerSystemBranch.exists_disjoint_system`: over a Noetherian ring, in finitely many
  variables, every polynomial ideal has a comprehensive Gröbner system whose conditions are
  pairwise disjoint and have prime equations, each branch consisting of numerators of a reduced
  basis on its chart.

## References

* Volker Weispfenning, *Comprehensive Gröbner bases*, J. Symbolic Comput. 14 (1992), 1-29.
* Michael Wibmer, *Gröbner bases for families of affine or projective schemes*, J. Symbolic
  Comput. 42 (2007), 803-834 (arXiv:math/0608019v1). Theorem 11 there constructs comprehensive
  Gröbner systems by spreading out the generic Gröbner bases of the irreducible components of
  the parameter space; the induction here treats one component at a time.
-/

public section

open Function MvPolynomial

namespace TauCeti

variable {σ A : Type*} [CommRing A]

namespace BasicCondition

/-- The polynomials `G` over `A` are *numerators of a reduced basis on the chart* of the basic
condition `c = (a, s)` if there is a reduced monic Gröbner basis `H` of the extension of `I` to
the coordinate ring `(A ⧸ a)[1/s]` of `c` such that the image of `G` in `(A ⧸ a)[1/s][σ]` is
`{s * h | h ∈ H}`. -/
def IsChartNumerators (c : BasicCondition A) (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ A)) (G : Set (MvPolynomial σ A)) : Prop :=
  ∃ H : Set (MvPolynomial σ c.coordinateRing),
    m.IsReducedGroebnerBasis H (I.map (map c.coefficientMap)) ∧
      map c.coefficientMap '' G = (fun h ↦ C (c.coefficientMap c.inequation) * h) '' H

variable {c : BasicCondition A} {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ A)}
  {G : Set (MvPolynomial σ A)} {p : PrimeSpectrum A}

/-- Specializing to a residue field factors through the coordinate ring of the condition. -/
private theorem map_residueField_eq (hp : p ∈ c.carrier) (f : MvPolynomial σ A) :
    map (algebraMap A p.asIdeal.ResidueField) f =
      map (c.toResidueField p hp) (map c.coefficientMap f) := by
  have hcomp : (c.toResidueField p hp).comp c.coefficientMap = algebraMap A _ :=
    RingHom.ext (toResidueField_coefficientMap c p hp)
  rw [map_map, hcomp]

/-- The fibre ideal at a prime of the condition is the extension of the chart ideal along the map
from the coordinate ring to the residue field. -/
private theorem fiberIdeal_eq_map_toResidueField (hp : p ∈ c.carrier) :
    I.fiberIdeal p =
      (I.map (map c.coefficientMap)).map (map (c.toResidueField p hp)) := by
  rw [Ideal.map_map, Ideal.fiberIdeal_def]
  exact congrArg (I.map ·) (RingHom.ext (map_residueField_eq hp))

/-- The image of the inequation in the residue field of a prime of the condition is a unit. -/
private theorem isUnit_algebraMap_inequation (hp : p ∈ c.carrier) :
    IsUnit (algebraMap A p.asIdeal.ResidueField c.inequation) := by
  rw [← toResidueField_coefficientMap c p hp]
  exact c.isUnit_coefficientMap_inequation.map _

/-- If `g` maps to `s * h` on the chart, then it specializes to `s(p) * h(p)` at a prime `p` of
the condition. -/
private theorem map_residueField_eq_C_mul (hp : p ∈ c.carrier) {g : MvPolynomial σ A}
    {h : MvPolynomial σ c.coordinateRing}
    (hgh : map c.coefficientMap g = C (c.coefficientMap c.inequation) * h) :
    map (algebraMap A p.asIdeal.ResidueField) g =
      C (algebraMap A p.asIdeal.ResidueField c.inequation) * map (c.toResidueField p hp) h := by
  rw [map_residueField_eq hp, hgh, map_mul, map_C, toResidueField_coefficientMap]

/-- **Leading exponents on a branch.** Numerators of a reduced basis on the chart of `c`
specialize, at every prime of `c`, to polynomials with the same leading exponent as over the
coordinate ring of `c`. In particular this leading exponent does not depend on the prime. -/
theorem IsChartNumerators.degree_map_residueField (hG : c.IsChartNumerators m I G)
    (hp : p ∈ c.carrier) {g : MvPolynomial σ A} (hg : g ∈ G) :
    m.degree (map (algebraMap A p.asIdeal.ResidueField) g) =
      m.degree (map c.coefficientMap g) := by
  obtain ⟨H, hH, hGH⟩ := hG
  obtain ⟨h, hh, hgh⟩ : map c.coefficientMap g ∈ _ '' H := hGH ▸ Set.mem_image_of_mem _ hg
  replace hgh : map c.coefficientMap g = C (c.coefficientMap c.inequation) * h := hgh.symm
  rw [map_residueField_eq_C_mul hp hgh, hgh, ← smul_eq_C_mul, ← smul_eq_C_mul,
    m.degree_smul_of_isRegular (isUnit_algebraMap_inequation hp).isRegular,
    m.degree_smul_of_isRegular c.isUnit_coefficientMap_inequation.isRegular,
    m.degree_map_of_isUnit_leadingCoeff _ (hH.monic h hh).isUnit_leadingCoeff]

/-- **Standard monomials on a branch.** If `c` carries numerators of a reduced basis for `I`,
then at every prime of `c` the fibre ideal of `I` has the standard monomials of the extension of
`I` to the coordinate ring of `c`. In particular the fibre ideals at the primes of `c` all have
the same leading exponents. -/
theorem IsChartNumerators.standardMonomials_fiberIdeal (hG : c.IsChartNumerators m I G)
    (hp : p ∈ c.carrier) :
    m.standardMonomials (I.fiberIdeal p) = m.standardMonomials (I.map (map c.coefficientMap)) := by
  obtain ⟨H, hH, -⟩ := hG
  rw [fiberIdeal_eq_map_toResidueField hp]
  exact hH.isGroebnerBasis.standardMonomials_map _
    fun h hh _ ↦ (hH.monic h hh).isUnit_leadingCoeff

/-- **Gröbner bases on a branch.** If `G` consists of numerators of a reduced basis on the chart
of `c`, then its image in `κ(p)[σ]` is a Gröbner basis of the fibre ideal of `I` at every prime
`p` of `c`. -/
theorem IsChartNumerators.isGroebnerBasis_fiberIdeal (hG : c.IsChartNumerators m I G)
    (hp : p ∈ c.carrier) :
    m.IsGroebnerBasis (map (algebraMap A p.asIdeal.ResidueField) '' G) (I.fiberIdeal p) := by
  obtain ⟨H, hH, hGH⟩ := hG
  have hHp := (hH.map (c.toResidueField p hp)).isGroebnerBasis
  rw [← fiberIdeal_eq_map_toResidueField hp] at hHp
  have hu := isUnit_algebraMap_inequation hp
  rw [MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree fun g _ hg ↦
    isUnit_iff_ne_zero.2 (m.leadingCoeff_ne_zero_iff.2 hg)]
  refine ⟨Set.image_subset_iff.2 fun g hg ↦ ?_, fun f hf hf0 ↦ ?_⟩
  · -- Each `g ∈ G` specializes to a multiple of the specialization of an element of `H`.
    obtain ⟨h, hh, hgh⟩ : map c.coefficientMap g ∈ _ '' H := hGH ▸ Set.mem_image_of_mem _ hg
    rw [Set.mem_preimage, map_residueField_eq_C_mul hp hgh.symm]
    exact Ideal.mul_mem_left _ _ (hHp.subset (Set.mem_image_of_mem _ hh))
  obtain ⟨_, ⟨h, hh, rfl⟩, -, hle⟩ := hHp.exists_degree_le_degree hf hf0
  -- The basis element `h` of the chart comes from some `g ∈ G`, whose specialization is a unit
  -- multiple of the specialization of `h`.
  obtain ⟨g, hg, hgh⟩ : C (c.coefficientMap c.inequation) * h ∈ map c.coefficientMap '' G :=
    hGH ▸ Set.mem_image_of_mem _ hh
  refine ⟨_, Set.mem_image_of_mem _ hg, ?_, ?_⟩ <;> rw [map_residueField_eq_C_mul hp hgh]
  · exact mul_ne_zero (C_ne_zero.2 hu.ne_zero) ((hH.monic h hh).map _).ne_zero
  · rwa [← smul_eq_C_mul, m.degree_smul_of_isRegular hu.isRegular]

/-- **Spreading out at a prime.** Let `p` be a prime of `A` and `t ∉ p`. In finitely many
variables, there are `s ∉ p` divisible by `t` and a finite subset `G` of `I` consisting of
numerators of a reduced basis on the chart of the condition `V(p) ∩ D(s)`.

The reduced basis is the spreading out of the reduced Gröbner basis of the generic fibre of `I`
over `A ⧸ p`, and `G` consists of numerators of its elements, lifted from `(A ⧸ p)[σ]` to `I`. -/
theorem exists_isChartNumerators [Finite σ] (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ A))
    (p : Ideal A) [p.IsPrime] {t : A} (ht : t ∉ p) :
    ∃ s ∉ p, t ∣ s ∧ ∃ G : Finset (MvPolynomial σ A), (G : Set (MvPolynomial σ A)) ⊆ I ∧
      (⟨p, s⟩ : BasicCondition A).IsChartNumerators m I G := by
  obtain ⟨s₀, hs₀, H₀, hH₀fin, hH₀, hnum⟩ :=
    m.exists_isReducedGroebnerBasis_away (I.map (map (Ideal.Quotient.mk p)))
  obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective s₀
  have hs' : s' ∉ p := fun h ↦ hs₀ (Ideal.Quotient.eq_zero_iff_mem.2 h)
  set c : BasicCondition A := ⟨p, s' * t⟩
  have hst : s' * t ∉ p := fun h ↦ (Ideal.IsPrime.mem_or_mem inferInstance h).elim hs' ht
  have : IsDomain c.coordinateRing :=
    IsLocalization.Away.isDomain (S := c.coordinateRing)
      fun h ↦ hst (Ideal.Quotient.eq_zero_iff_mem.1 h)
  -- The chart `(A ⧸ p)[1/s']` of the spread-out basis maps to the coordinate ring of `c`.
  have hunit : IsUnit (algebraMap (A ⧸ p) c.coordinateRing (Ideal.Quotient.mk p s')) :=
    IsLocalization.Away.isUnit_of_dvd (Ideal.Quotient.mk p (s' * t))
      (map_dvd _ (dvd_mul_right s' t))
  set ψ := IsLocalization.Away.lift (S := Localization.Away (Ideal.Quotient.mk p s'))
    (Ideal.Quotient.mk p s') hunit
  have hψ : ψ.comp ((algebraMap (A ⧸ p) _).comp (Ideal.Quotient.mk p)) = c.coefficientMap := by
    rw [← RingHom.comp_assoc, IsLocalization.Away.lift_comp, coefficientMap_def]
  have hmap (f : MvPolynomial σ A) : map c.coefficientMap f =
      map ψ (map (algebraMap (A ⧸ p) _) (map (Ideal.Quotient.mk p) f)) := by
    rw [map_map, map_map, RingHom.comp_assoc, hψ]
  -- Lift the numerators of the spread-out basis from `(A ⧸ p)[σ]` to `I`.
  have hlift (h : MvPolynomial σ (Localization.Away (Ideal.Quotient.mk p s'))) (hh : h ∈ H₀) :
      ∃ g ∈ I, map (algebraMap (A ⧸ p) _) (map (Ideal.Quotient.mk p) g) =
        C (algebraMap (A ⧸ p) _ (Ideal.Quotient.mk p s')) * h := by
    obtain ⟨f, hf, hfh⟩ := hnum h hh
    obtain ⟨g, hg, rfl⟩ := (Ideal.mem_map_iff_of_surjective _
      (map_surjective _ Ideal.Quotient.mk_surjective)).1 hf
    exact ⟨g, hg, hfh⟩
  choose! num hnumI hnumh using hlift
  refine ⟨s' * t, hst, dvd_mul_left _ _, (hH₀fin.image fun h ↦ C t * num h).toFinset, ?_,
    map ψ '' H₀, ?_, ?_⟩
  · intro g hg
    obtain ⟨h, hh, rfl⟩ := (Set.Finite.mem_toFinset _).1 hg
    exact I.mul_mem_left _ (hnumI h hh)
  · have hI : ((I.map (map (Ideal.Quotient.mk p))).map
        (map (algebraMap (A ⧸ p) (Localization.Away (Ideal.Quotient.mk p s'))))).map (map ψ) =
          I.map (map c.coefficientMap) := by
      rw [Ideal.map_map, Ideal.map_map]
      exact congrArg (I.map ·) (RingHom.ext fun f ↦ (hmap f).symm)
    exact hI ▸ hH₀.map ψ
  · rw [Set.Finite.coe_toFinset, Set.image_image, Set.image_image]
    refine Set.image_congr fun h hh ↦ ?_
    have hs : ψ (algebraMap (A ⧸ p) _ (Ideal.Quotient.mk p s')) = c.coefficientMap s' := by
      rw [← hψ, RingHom.comp_apply, RingHom.comp_apply]
    rw [map_mul (map c.coefficientMap), map_C, hmap, hnumh h hh, map_mul (map ψ), map_C, hs,
      ← mul_assoc, ← C_mul, ← map_mul c.coefficientMap, mul_comm t]

end BasicCondition

/-- A *branch* of a parametric Gröbner system for the ideal `I` of `A[σ]`: a basic condition
`V(a) ∩ D(s)` on the parameters together with a finite subset of `I` that specializes to a
Gröbner basis of the fibre ideal of `I` at every prime of the condition. The polynomial set may be
empty; it then specializes to a Gröbner basis exactly at the primes where the fibre ideal is
zero. -/
@[ext]
structure GroebnerSystemBranch (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ A)) where
  /-- The basic condition on the parameters on which the branch is valid. -/
  condition : BasicCondition A
  /-- The polynomials of the branch. -/
  polynomials : Finset (MvPolynomial σ A)
  /-- The polynomials of the branch belong to the ideal. -/
  polynomials_subset : (polynomials : Set (MvPolynomial σ A)) ⊆ I
  /-- At every prime of the condition, the polynomials specialize to a Gröbner basis of the
  fibre ideal. -/
  isGroebnerBasis_fiberIdeal : ∀ p ∈ condition.carrier,
    m.IsGroebnerBasis (map (algebraMap A p.asIdeal.ResidueField) '' polynomials) (I.fiberIdeal p)

namespace GroebnerSystemBranch

variable {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ A)}

/-- The branch given by numerators of a reduced basis on the chart of a basic condition. -/
def ofIsChartNumerators (c : BasicCondition A) (G : Finset (MvPolynomial σ A))
    (hGI : (G : Set (MvPolynomial σ A)) ⊆ I) (hG : c.IsChartNumerators m I G) :
    GroebnerSystemBranch m I where
  condition := c
  polynomials := G
  polynomials_subset := hGI
  isGroebnerBasis_fiberIdeal _ hp := hG.isGroebnerBasis_fiberIdeal hp

@[simp]
theorem ofIsChartNumerators_condition (c : BasicCondition A) (G : Finset (MvPolynomial σ A))
    (hGI : (G : Set (MvPolynomial σ A)) ⊆ I) (hG : c.IsChartNumerators m I G) :
    (ofIsChartNumerators c G hGI hG).condition = c :=
  (rfl)

@[simp]
theorem ofIsChartNumerators_polynomials (c : BasicCondition A) (G : Finset (MvPolynomial σ A))
    (hGI : (G : Set (MvPolynomial σ A)) ⊆ I) (hG : c.IsChartNumerators m I G) :
    (ofIsChartNumerators c G hGI hG).polynomials = G :=
  (rfl)

/-- The restriction of a branch to a basic condition contained in its condition. -/
def restrict (b : GroebnerSystemBranch m I) (c : BasicCondition A)
    (hc : c.carrier ⊆ b.condition.carrier) : GroebnerSystemBranch m I where
  condition := c
  polynomials := b.polynomials
  polynomials_subset := b.polynomials_subset
  isGroebnerBasis_fiberIdeal p hp := b.isGroebnerBasis_fiberIdeal p (hc hp)

@[simp]
theorem restrict_condition (b : GroebnerSystemBranch m I) (c : BasicCondition A)
    (hc : c.carrier ⊆ b.condition.carrier) : (b.restrict c hc).condition = c :=
  (rfl)

@[simp]
theorem restrict_polynomials (b : GroebnerSystemBranch m I) (c : BasicCondition A)
    (hc : c.carrier ⊆ b.condition.carrier) : (b.restrict c hc).polynomials = b.polynomials :=
  (rfl)

/-- The common refinement of two branches: the condition `(a ⊔ a', s * s')`, whose carrier is
the intersection of the two carriers, with the union of the two polynomial sets. -/
def inf [DecidableEq (MvPolynomial σ A)] (b b' : GroebnerSystemBranch m I) :
    GroebnerSystemBranch m I where
  condition := ⟨b.condition.equations ⊔ b'.condition.equations,
    b.condition.inequation * b'.condition.inequation⟩
  polynomials := b.polynomials ∪ b'.polynomials
  polynomials_subset := by
    rw [Finset.coe_union, Set.union_subset_iff]
    exact ⟨b.polynomials_subset, b'.polynomials_subset⟩
  isGroebnerBasis_fiberIdeal p hp := by
    rw [BasicCondition.carrier_sup_mul] at hp
    refine (b.isGroebnerBasis_fiberIdeal p hp.1).mono
      (Set.image_mono (by simp)) (Set.image_subset_iff.2 fun g hg ↦ ?_)
    rw [Finset.coe_union] at hg
    exact I.map_mem_fiberIdeal p (hg.elim (b.polynomials_subset ·) (b'.polynomials_subset ·))

@[simp]
theorem carrier_condition_inf [DecidableEq (MvPolynomial σ A)] (b b' : GroebnerSystemBranch m I) :
    (b.inf b').condition.carrier = b.condition.carrier ∩ b'.condition.carrier :=
  BasicCondition.carrier_sup_mul _ _

theorem inf_condition [DecidableEq (MvPolynomial σ A)] (b b' : GroebnerSystemBranch m I) :
    (b.inf b').condition = ⟨b.condition.equations ⊔ b'.condition.equations,
      b.condition.inequation * b'.condition.inequation⟩ :=
  (rfl)

@[simp]
theorem inf_polynomials [DecidableEq (MvPolynomial σ A)] (b b' : GroebnerSystemBranch m I) :
    (b.inf b').polynomials = b.polynomials ∪ b'.polynomials :=
  (rfl)

/-- The branch with the equations of its condition replaced by their radical. It has the same
carrier, and its chart is reduced (`TauCeti.BasicCondition.isReduced_coordinateRing`). -/
def radical (b : GroebnerSystemBranch m I) : GroebnerSystemBranch m I :=
  b.restrict ⟨b.condition.equations.radical, b.condition.inequation⟩
    (BasicCondition.carrier_radical _).subset

@[simp]
theorem radical_condition (b : GroebnerSystemBranch m I) :
    b.radical.condition = ⟨b.condition.equations.radical, b.condition.inequation⟩ :=
  (rfl)

@[simp]
theorem radical_polynomials (b : GroebnerSystemBranch m I) :
    b.radical.polynomials = b.polynomials :=
  (rfl)

/-- **Common refinement of Gröbner systems.** If the conditions of two families of branches
cover `Spec A`, then so do the conditions of their pairwise common refinements. -/
theorem exists_mem_carrier_condition_inf [DecidableEq (MvPolynomial σ A)] {ι κ : Type*}
    {b : ι → GroebnerSystemBranch m I} {b' : κ → GroebnerSystemBranch m I}
    (hb : ∀ p, ∃ i, p ∈ (b i).condition.carrier) (hb' : ∀ p, ∃ j, p ∈ (b' j).condition.carrier)
    (p : PrimeSpectrum A) : ∃ ij : ι × κ, p ∈ ((b ij.1).inf (b' ij.2)).condition.carrier := by
  obtain ⟨i, hi⟩ := hb p
  obtain ⟨j, hj⟩ := hb' p
  exact ⟨(i, j), by rw [carrier_condition_inf]; exact ⟨hi, hj⟩⟩

/-- **Common refinement of disjoint Gröbner systems.** If two families of branches have pairwise
disjoint conditions, then so do their pairwise common refinements. -/
theorem pairwise_disjoint_carrier_condition_inf [DecidableEq (MvPolynomial σ A)] {ι κ : Type*}
    {b : ι → GroebnerSystemBranch m I} {b' : κ → GroebnerSystemBranch m I}
    (hb : Pairwise (Disjoint on fun i ↦ (b i).condition.carrier))
    (hb' : Pairwise (Disjoint on fun j ↦ (b' j).condition.carrier)) :
    Pairwise (Disjoint on fun ij : ι × κ ↦ ((b ij.1).inf (b' ij.2)).condition.carrier) := by
  intro ij kl hne
  simp only [Function.onFun, carrier_condition_inf]
  by_cases h : ij.1 = kl.1
  · exact (hb' fun h' ↦ hne (Prod.ext h h')).mono Set.inter_subset_right Set.inter_subset_right
  · exact (hb h).mono Set.inter_subset_left Set.inter_subset_left

variable [IsNoetherianRing A] [Finite σ]

/-- The step of the Noetherian induction: a prime `p` minimal over `a`, an element `s ∉ p`, and
a branch on `V(p) ∩ D(s)` such that `V(a)` is the union of this carrier and `V(a) ∩ V(s)`. -/
private theorem exists_branch_minimalPrime (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ A))
    {a : Ideal A} (ha : a ≠ ⊤) :
    ∃ (p : Ideal A) (_ : p.IsPrime) (s : A) (G : Finset (MvPolynomial σ A))
      (_ : (G : Set (MvPolynomial σ A)) ⊆ I),
      (⟨p, s⟩ : BasicCondition A).IsChartNumerators m I G ∧ a ≤ p ∧ s ∉ p ∧
        ∀ q : PrimeSpectrum A, a ≤ q.asIdeal → s ∉ q.asIdeal → p ≤ q.asIdeal := by
  classical
  obtain ⟨⟨p, hp⟩⟩ := Ideal.nonempty_minimalPrimes ha
  have : p.IsPrime := hp.1.1
  -- Every other minimal prime `q` over `a` contains an element `x q ∉ p`.
  have hx (q : Ideal A) (hq : q ∈ a.minimalPrimes) (hqp : q ≠ p) : ∃ x ∈ q, x ∉ p := by
    by_contra! h
    exact hqp (le_antisymm h (hp.2 hq.1 h))
  choose! x hxq hxp using hx
  set F := (a.finite_minimalPrimes_of_isNoetherianRing A).toFinset.erase p
  have hF : ∏ q ∈ F, x q ∉ p := by
    rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨q, hq, hxq'⟩
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hq
    exact hxp q hq.2 hq.1 hxq'
  obtain ⟨s, hsp, hfs, G, hGI, hG⟩ := BasicCondition.exists_isChartNumerators m I p hF
  refine ⟨p, inferInstance, s, G, hGI, hG, hp.1.2, hsp, fun q haq hsq ↦ ?_⟩
  -- A prime over `a` not containing `s` contains a minimal prime over `a`, which must be `p`.
  obtain ⟨q', hq', hq'q⟩ := Ideal.exists_minimalPrimes_le haq
  by_cases hq'p : q' = p
  · exact hq'p ▸ hq'q
  refine absurd (Ideal.mem_of_dvd _ hfs ?_) hsq
  exact Ideal.prod_mem _ (Finset.mem_erase.2 ⟨hq'p, (Set.Finite.mem_toFinset _).2 hq'⟩)
    (hq'q (hxq q' hq' hq'p))

/-- Noetherian induction: the closed subset `V(a)` of `Spec A` is covered by finitely many
pairwise disjoint branches with prime equations, consisting of numerators of reduced bases. -/
private theorem exists_disjoint_system_zeroLocus (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ A)) (a : Ideal A) :
    ∃ (n : ℕ) (b : Fin n → GroebnerSystemBranch m I),
      (∀ q : PrimeSpectrum A, a ≤ q.asIdeal ↔ ∃ i, q ∈ (b i).condition.carrier) ∧
      Pairwise (Disjoint on fun i ↦ (b i).condition.carrier) ∧
      ∀ i, (b i).condition.equations.IsPrime ∧
        (b i).condition.IsChartNumerators m I (b i).polynomials := by
  induction a using WellFoundedGT.induction with | _ a ih
  by_cases ha : a = ⊤
  · subst ha
    exact ⟨0, Fin.elim0, fun q ↦ by simpa using q.isPrime.ne_top, fun i ↦ i.elim0,
      fun i ↦ i.elim0⟩
  obtain ⟨p, hp, s, G, hGI, hG, hap, hsp, hcov₀⟩ := exists_branch_minimalPrime m I ha
  -- Cover the rest `V(a) ∩ V(s)` of `V(a)`, which is strictly smaller.
  have hlt : a < a ⊔ Ideal.span {s} :=
    lt_of_le_of_ne le_sup_left fun h ↦ hsp (hap (h ▸ Ideal.mem_sup_right
      (Ideal.mem_span_singleton_self s)))
  obtain ⟨n, b, hcov, hdisj, hb⟩ := ih _ hlt
  have hmem (q : PrimeSpectrum A) : (∃ i, q ∈ (b i).condition.carrier) ↔
      a ≤ q.asIdeal ∧ s ∈ q.asIdeal := by
    rw [← hcov, sup_le_iff, Ideal.span_singleton_le_iff_mem]
  refine ⟨n + 1, Fin.cons (ofIsChartNumerators ⟨p, s⟩ G hGI hG) b, fun q ↦ ?_, ?_, ?_⟩
  · simp only [Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, ofIsChartNumerators_condition,
      hmem]
    rw [BasicCondition.mem_carrier]
    by_cases hsq : s ∈ q.asIdeal
    · exact ⟨fun haq ↦ Or.inr ⟨haq, hsq⟩, fun h ↦ h.elim (fun h ↦ (h.2 hsq).elim) And.left⟩
    · exact ⟨fun haq ↦ Or.inl ⟨hcov₀ q haq hsq, hsq⟩,
        fun h ↦ h.elim (fun h ↦ hap.trans h.1) fun h ↦ (hsq h.2).elim⟩
  · -- The new branch lies in `D(s)` and the previous ones in `V(s)`.
    have h₀ (j : Fin n) : Disjoint (⟨p, s⟩ : BasicCondition A).carrier (b j).condition.carrier :=
      Set.disjoint_left.2 fun q hq hq' ↦
        (BasicCondition.mem_carrier.1 hq).2 ((hmem q).1 ⟨j, hq'⟩).2
    intro i j hij
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp only [Function.onFun, Fin.cons_zero, Fin.cons_succ, ofIsChartNumerators_condition]
    · exact absurd rfl hij
    · exact h₀ _
    · exact (h₀ _).symm
    · exact hdisj fun h ↦ hij (congrArg Fin.succ h)
  · intro i
    induction i using Fin.cases with
    | zero => exact ⟨hp, hG⟩
    | succ i => simpa only [Fin.cons_succ] using hb i

variable (m) (I) in
/-- **Existence of disjoint comprehensive Gröbner systems.** Let `A` be a Noetherian ring and
`I` an ideal of `A[σ]` with `σ` finite. Then there are finitely many branches for `I` whose
conditions are pairwise disjoint and cover `Spec A`. Moreover the equations of each condition
form a prime ideal, and the polynomials of each branch are numerators of a reduced basis on its
chart. Consequently the fibre ideals at the primes of one condition all have the same standard
monomials (`TauCeti.BasicCondition.IsChartNumerators.standardMonomials_fiberIdeal`), and each
polynomial of the branch has the same leading exponent at all these primes
(`TauCeti.BasicCondition.IsChartNumerators.degree_map_residueField`). -/
theorem exists_disjoint_system :
    ∃ (n : ℕ) (b : Fin n → GroebnerSystemBranch m I),
      (∀ p : PrimeSpectrum A, ∃ i, p ∈ (b i).condition.carrier) ∧
      Pairwise (Disjoint on fun i ↦ (b i).condition.carrier) ∧
      ∀ i, (b i).condition.equations.IsPrime ∧
        (b i).condition.IsChartNumerators m I (b i).polynomials := by
  obtain ⟨n, b, hcov, hdisj, hb⟩ := exists_disjoint_system_zeroLocus m I ⊥
  exact ⟨n, b, fun p ↦ (hcov p).1 bot_le, hdisj, hb⟩

end GroebnerSystemBranch

end TauCeti
