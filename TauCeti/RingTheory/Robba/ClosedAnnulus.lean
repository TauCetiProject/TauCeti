/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Robba.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Algebra.Algebra.TransferInstance
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.Topology.UniformSpace.UniformConvergence.Weighted

/-!
# Laurent series on a closed annulus

For positive real endpoints `r ≤ s`, Laurent series converging at both endpoints converge at
all radii in `[r, s]`. Over a complete ultrametric normed ring, Cauchy convolution and the norm
`max (|f|ᵣ, |f|ₛ)` make these series a complete normed ring. Over a complete ultrametric normed
field they form a Banach algebra. When `[NormOneClass R]`, the norms
of `t` and `t⁻¹` are `s` and `r⁻¹`, respectively. The construction allows arbitrary positive radii
and either characteristic.

`closedAnnulusCoeff` is the coefficient submodule, and `ClosedAnnulusRing` equips it with convergent
convolution. Over a complete ultrametric normed ring, series with finite support are dense in the
endpoint maximum norm. For commutative coefficients, the range of
`ClosedAnnulusRing.ofLaurentPolynomial` consists exactly of these finite-support series.
Restriction to a smaller closed annulus has dense range, preserves coefficients and decreases
the norm. For a compact window `[α, β]` with `max 0 r < α ≤ β < 1`,
`RobbaRing.annulusToClosedAnnulus` also preserves coefficients and has dense range.

Over a complete ultrametric normed field `K`, the closed annulus has a universal property:
continuous `K`-algebra homomorphisms to a complete ultrametric `K`-algebra `B` are determined by the
image of `t`, and every unit `w` of `B` with `‖w‖ ≤ s` and `‖w⁻¹‖ ≤ r⁻¹` is the image of `t` under
the evaluation `ClosedAnnulusRing.lift`.

The convolution estimates come from `TauCeti.RingTheory.Robba.Basic`. Completeness uses the
weighted uniform coefficient limit of `TauCeti.exists_uniform_weighted_error_le`.

## References

* M. Lazard, *Les zéros des fonctions analytiques d'une variable sur un corps valué complet*,
  Publ. Math. IHÉS 14 (1962), §2, (2.1)–(2.6).
* K. S. Kedlaya, *Slope filtrations revisited*, Doc. Math. 10 (2005), Definition 2.4.2.
-/

public section

open Filter Topology
open scoped DiscreteConvolution

namespace TauCeti

section Coeff

variable (R : Type*) [SeminormedRing R]

/-- Laurent coefficient families converging at the endpoints `r` and `s`. When `0 < r ≤ s`,
these are precisely the families converging at every radius in the closed annulus `[r, s]`. -/
def closedAnnulusCoeff (r s : ℝ) : Submodule R (ℤ → R) where
  carrier := {a | LaurentConvergesAt r a ∧ LaurentConvergesAt s a}
  zero_mem' := ⟨laurentConvergesAt_zero _, laurentConvergesAt_zero _⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  smul_mem' c _ ha := ⟨ha.1.smul c, ha.2.smul c⟩

variable {R}

/-- Membership in the coefficient module is convergence at both endpoints. -/
@[simp]
theorem mem_closedAnnulusCoeff {r s : ℝ} {a : ℤ → R} :
    a ∈ closedAnnulusCoeff R r s ↔ LaurentConvergesAt r a ∧ LaurentConvergesAt s a :=
  (Iff.rfl)

/-- Endpoint convergence is equivalent to convergence on the whole closed annulus. -/
theorem mem_closedAnnulusCoeff_iff_forall_mem_Icc {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    {a : ℤ → R} :
    a ∈ closedAnnulusCoeff R r s ↔ ∀ ρ ∈ Set.Icc r s, LaurentConvergesAt ρ a := by
  exact ⟨fun ha _ hρ ↦ ha.1.of_endpoints ha.2 hr hρ.1 hρ.2,
    fun ha ↦ ⟨ha r ⟨le_rfl, hrs⟩, ha s ⟨hrs, le_rfl⟩⟩⟩

/-- Restriction to a smaller closed annulus preserves convergence. -/
theorem closedAnnulusCoeff_le {r s r' s' : ℝ} (hr : 0 < r) (hrr' : r ≤ r')
    (hr's' : r' ≤ s') (hs's : s' ≤ s) :
    closedAnnulusCoeff R r s ≤ closedAnnulusCoeff R r' s' := fun _ ha ↦
  ⟨ha.1.of_endpoints ha.2 hr hrr' (hr's'.trans hs's),
    ha.1.of_endpoints ha.2 hr (hrr'.trans hr's') hs's⟩

/-- Laurent coefficient families converging at both endpoints. For positive endpoints over a
complete ultrametric normed ring, multiplication is Cauchy convolution and the norm is the
maximum of the endpoint Gauss norms. -/
structure ClosedAnnulusRing (R : Type*) [SeminormedRing R] (r s : ℝ) where
  /-- Form a closed-annulus series from a family converging at both endpoints. -/
  ofCoeffs ::
  /-- The Laurent coefficient family. -/
  coeffs : ℤ → R
  /-- The coefficients converge at both endpoints. -/
  coeff_mem : coeffs ∈ closedAnnulusCoeff R r s

namespace ClosedAnnulusRing

variable {r s : ℝ}

/-- The coefficient bijection with the endpoint-convergent submodule. -/
def coeffEquiv : ClosedAnnulusRing R r s ≃ closedAnnulusCoeff R r s where
  toFun f := ⟨f.coeffs, f.coeff_mem⟩
  invFun a := ofCoeffs a.val a.property
  left_inv _ := rfl
  right_inv _ := rfl

/-- The additive group of closed-annulus series uses coefficientwise addition and negation. -/
instance : AddCommGroup (ClosedAnnulusRing R r s) :=
  coeffEquiv.addCommGroup

/-- View a closed-annulus series as its Laurent coefficient family. -/
instance : CoeOut (ClosedAnnulusRing R r s) (ℤ → R) :=
  ⟨coeffs⟩

/-- Passing to the coefficient submodule preserves the Laurent coefficient family. -/
@[simp]
theorem coe_coeffEquiv_apply (f : ClosedAnnulusRing R r s) :
    (coeffEquiv f : ℤ → R) = (f : ℤ → R) := (rfl)

/-- The series associated to an endpoint-convergent family has the given coefficients. -/
@[simp]
theorem coe_coeffEquiv_symm_apply (a : closedAnnulusCoeff R r s) :
    (coeffEquiv.symm a : ℤ → R) = (a : ℤ → R) := (rfl)

@[simp]
theorem coe_zero : ((0 : ClosedAnnulusRing R r s) : ℤ → R) = 0 := (rfl)

@[simp]
theorem coe_add (f g : ClosedAnnulusRing R r s) :
    ((f + g : ClosedAnnulusRing R r s) : ℤ → R) = (f : ℤ → R) + (g : ℤ → R) := (rfl)

@[simp]
theorem coe_neg (f : ClosedAnnulusRing R r s) :
    ((-f : ClosedAnnulusRing R r s) : ℤ → R) = -(f : ℤ → R) := (rfl)

@[simp]
theorem coe_sub (f g : ClosedAnnulusRing R r s) :
    ((f - g : ClosedAnnulusRing R r s) : ℤ → R) = (f : ℤ → R) - (g : ℤ → R) := (rfl)

/-- Evaluation at a Laurent degree as an additive homomorphism. -/
def coeffAddHom (n : ℤ) : ClosedAnnulusRing R r s →+ R where
  toFun f := (f : ℤ → R) n
  map_zero' := (rfl)
  map_add' _ _ := (rfl)

@[simp]
theorem coeffAddHom_apply (n : ℤ) (f : ClosedAnnulusRing R r s) :
    coeffAddHom n f = (f : ℤ → R) n := (rfl)

@[simp]
theorem coe_ofCoeffs (a : ℤ → R) (ha : a ∈ closedAnnulusCoeff R r s) :
    (ofCoeffs a ha : ℤ → R) = a := (rfl)

@[simp]
theorem ofCoeffs_coe (f : ClosedAnnulusRing R r s) : ofCoeffs (f : ℤ → R) f.coeff_mem = f :=
  (rfl)

/-- A closed-annulus series is determined by its Laurent coefficients. -/
@[ext]
theorem ext {f g : ClosedAnnulusRing R r s} (h : ∀ n, (f : ℤ → R) n = (g : ℤ → R) n) :
    f = g :=
  coeffEquiv.injective (Subtype.ext (funext h))

/-- Degree-zero coefficient families embed the nontrivial coefficient ring into the annulus. -/
instance [Nontrivial R] : Nontrivial (ClosedAnnulusRing R r s) :=
  Function.Injective.nontrivial (f := fun c : R ↦ ofCoeffs (Pi.single 0 c)
    ⟨laurentConvergesAt_single r 0 c, laurentConvergesAt_single s 0 c⟩)
    fun _ _ h ↦ Pi.single_injective (M := fun _ : ℤ ↦ R) 0 (congrArg coeffs h)

variable [Fact (0 < r)] [Fact (0 < s)]

/-- Endpoint convergence supplies convergent convolution and its associativity hypotheses. -/
instance [IsUltrametricDist R] [CompleteSpace R] :
    IsConvolutionRing (closedAnnulusCoeff R r s) where
  single_mem n c := ⟨laurentConvergesAt_single _ n c, laurentConvergesAt_single _ n c⟩
  addRingConvolution_mem ha hb :=
    ⟨ha.1.addRingConvolution (Fact.out) hb.1, ha.2.addRingConvolution (Fact.out) hb.2⟩
  addConvolutionExists ha hb := ha.1.addConvolutionExists (Fact.out) hb.1
  summable_sigma_addFiber_mul_mul ha hb hc :=
    ha.1.summable_sigma_addFiber_mul_mul (Fact.out) hb.1 hc.1

/-- The Laurent monomial with coefficient `c` in degree `n`. -/
def monomial [IsUltrametricDist R] [CompleteSpace R] (n : ℤ) (c : R) : ClosedAnnulusRing R r s :=
  coeffEquiv.symm (IsConvolutionRing.monomial n c)

@[simp]
theorem coe_monomial [IsUltrametricDist R] [CompleteSpace R] (n : ℤ) (c : R) :
    (monomial (r := r) (s := s) n c : ℤ → R) = Pi.single n c :=
  IsConvolutionRing.coe_monomial (S := closedAnnulusCoeff R r s) n c

variable [IsUltrametricDist R] [CompleteSpace R]

@[simp]
theorem monomial_zero_right (n : ℤ) : (monomial n 0 : ClosedAnnulusRing R r s) = 0 :=
  congrArg coeffEquiv.symm <|
    IsConvolutionRing.monomial_zero_right (S := closedAnnulusCoeff R r s) n

@[simp]
theorem monomial_add (n : ℤ) (a b : R) :
    (monomial n (a + b) : ClosedAnnulusRing R r s) = monomial n a + monomial n b :=
  congrArg coeffEquiv.symm <|
    IsConvolutionRing.monomial_add (S := closedAnnulusCoeff R r s) n a b

@[simp]
theorem monomial_neg (n : ℤ) (a : R) :
    (monomial n (-a) : ClosedAnnulusRing R r s) = -monomial n a :=
  congrArg coeffEquiv.symm <|
    IsConvolutionRing.monomial_neg (S := closedAnnulusCoeff R r s) n a

end ClosedAnnulusRing

end Coeff

namespace ClosedAnnulusRing

variable {R : Type*} [NormedRing R] [IsUltrametricDist R] [CompleteSpace R]
  {r s : ℝ} [hr : Fact (0 < r)] [hs : Fact (0 < s)]

omit [CompleteSpace R] in
/-- The endpoint maximum satisfies the ultrametric triangle inequality. -/
private theorem max_gaussNorm_add_le (f g : ClosedAnnulusRing R r s) :
    max (laurentGaussNorm r ((f + g : ClosedAnnulusRing R r s) : ℤ → R))
      (laurentGaussNorm s ((f + g : ClosedAnnulusRing R r s) : ℤ → R)) ≤
      max (max (laurentGaussNorm r (f : ℤ → R)) (laurentGaussNorm s (f : ℤ → R)))
        (max (laurentGaussNorm r (g : ℤ → R)) (laurentGaussNorm s (g : ℤ → R))) := by
  exact max_le
    ((laurentGaussNorm_add_le hr.out.le f.coeff_mem.1.bddAbove g.coeff_mem.1.bddAbove).trans
      (max_le_max (le_max_left _ _) (le_max_left _ _)))
    ((laurentGaussNorm_add_le hs.out.le f.coeff_mem.2.bddAbove g.coeff_mem.2.bddAbove).trans
      (max_le_max (le_max_right _ _) (le_max_right _ _)))

/-- The ring of closed-annulus series uses coefficientwise addition and Laurent Cauchy
convolution as multiplication. -/
noncomputable instance : Ring (ClosedAnnulusRing R r s) :=
  coeffEquiv.ring

@[simp]
theorem coe_one : ((1 : ClosedAnnulusRing R r s) : ℤ → R) = Pi.single 0 1 := (rfl)

/-- The coefficients of a product are the Laurent Cauchy convolution of the coefficient families. -/
@[simp]
theorem coe_mul (f g : ClosedAnnulusRing R r s) :
    ((f * g : ClosedAnnulusRing R r s) : ℤ → R) = (f : ℤ → R) ⋆ᵣ₊ (g : ℤ → R) := (rfl)

/-- The Cauchy product in degree `n` is a convergent sum in the coefficient ring. -/
theorem hasSum_coeff_mul (f g : ClosedAnnulusRing R r s) (n : ℤ) :
    HasSum (fun i ↦ (f : ℤ → R) (n - i) * (g : ℤ → R) i)
      (((f * g : ClosedAnnulusRing R r s) : ℤ → R) n) :=
  IsConvolutionRing.hasSum_coeff_mul (coeffEquiv f) (coeffEquiv g) n

/-- Laurent monomials multiply by adding degrees and multiplying coefficients in order. -/
@[simp]
theorem monomial_mul_monomial (m n : ℤ) (a b : R) :
    (monomial m a * monomial n b : ClosedAnnulusRing R r s) = monomial (m + n) (a * b) :=
  congrArg coeffEquiv.symm <|
    IsConvolutionRing.monomial_mul_monomial (S := closedAnnulusCoeff R r s) m n a b

@[simp]
theorem monomial_zero_one : (monomial 0 1 : ClosedAnnulusRing R r s) = 1 :=
  congrArg coeffEquiv.symm <|
    IsConvolutionRing.monomial_zero_one (S := closedAnnulusCoeff R r s)

/-- A Laurent monomial with a unit coefficient is a unit on the closed annulus. -/
theorem isUnit_monomial (n : ℤ) {a : R} (ha : IsUnit a) :
    IsUnit (monomial n a : ClosedAnnulusRing R r s) :=
  (IsConvolutionRing.isUnit_monomial (S := closedAnnulusCoeff R r s) n ha).map
    (coeffEquiv (R := R) (r := r) (s := s)).ringEquiv.symm

/-- The maximum of the two endpoint Gauss norms is submultiplicative. -/
private theorem max_gaussNorm_mul_le (f g : ClosedAnnulusRing R r s) :
    max (laurentGaussNorm r ((f * g : ClosedAnnulusRing R r s) : ℤ → R))
      (laurentGaussNorm s ((f * g : ClosedAnnulusRing R r s) : ℤ → R)) ≤
      max (laurentGaussNorm r (f : ℤ → R)) (laurentGaussNorm s (f : ℤ → R)) *
        max (laurentGaussNorm r (g : ℤ → R)) (laurentGaussNorm s (g : ℤ → R)) := by
  refine max_le ?_ ?_
  · exact (laurentGaussNorm_addRingConvolution_le hr.out
      f.coeff_mem.1.bddAbove g.coeff_mem.1.bddAbove).trans
      (mul_le_mul (le_max_left _ _) (le_max_left _ _) (laurentGaussNorm_nonneg _ _)
        (le_max_of_le_left (laurentGaussNorm_nonneg _ _)))
  · exact (laurentGaussNorm_addRingConvolution_le hs.out
      f.coeff_mem.2.bddAbove g.coeff_mem.2.bddAbove).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (laurentGaussNorm_nonneg _ _)
        (le_max_of_le_left (laurentGaussNorm_nonneg _ _)))

/-- The closed-annulus norm is the maximum of its endpoint Gauss norms. -/
noncomputable instance instNormedRing : NormedRing (ClosedAnnulusRing R r s) :=
  RingNorm.toNormedRing
    { toFun f := max (laurentGaussNorm r (f : ℤ → R)) (laurentGaussNorm s (f : ℤ → R))
      map_zero' := by simp
      add_le' f g := by
        exact (max_gaussNorm_add_le f g).trans
          (max_le_add_of_nonneg (le_max_of_le_left (laurentGaussNorm_nonneg _ _))
            (le_max_of_le_left (laurentGaussNorm_nonneg _ _)))
      neg' f := by simp
      mul_le' f g := by exact max_gaussNorm_mul_le f g
      eq_zero_of_map_eq_zero' f hf := by
        ext n
        have h := (le_laurentGaussNorm f.coeff_mem.1.bddAbove n).trans
          ((le_max_left _ _).trans hf.le)
        simpa only [coe_zero, Pi.zero_apply] using norm_eq_zero.mp
          ((nonpos_of_mul_nonpos_left h (zpow_pos hr.out n)).antisymm (norm_nonneg _)) }

/-- The norm is the maximum of the endpoint Gauss norms. -/
theorem norm_def (f : ClosedAnnulusRing R r s) :
    ‖f‖ = max (laurentGaussNorm r (f : ℤ → R)) (laurentGaussNorm s (f : ℤ → R)) := (rfl)

/-- Every coefficient is bounded in both endpoint weights by the norm. -/
theorem norm_coeff_mul_zpow_le (f : ClosedAnnulusRing R r s) (n : ℤ) :
    ‖(f : ℤ → R) n‖ * r ^ n ≤ ‖f‖ ∧ ‖(f : ℤ → R) n‖ * s ^ n ≤ ‖f‖ :=
  ⟨(le_laurentGaussNorm f.coeff_mem.1.bddAbove n).trans (le_max_left _ _),
    (le_laurentGaussNorm f.coeff_mem.2.bddAbove n).trans (le_max_right _ _)⟩

/-- A norm bound is equivalent to the two endpoint weighted coefficient bounds. -/
theorem norm_le_iff {f : ClosedAnnulusRing R r s} {C : ℝ} :
    ‖f‖ ≤ C ↔ ∀ n, ‖(f : ℤ → R) n‖ * r ^ n ≤ C ∧ ‖(f : ℤ → R) n‖ * s ^ n ≤ C := by
  exact ⟨fun h n ↦ ⟨(norm_coeff_mul_zpow_le f n).1.trans h,
    (norm_coeff_mul_zpow_le f n).2.trans h⟩,
    fun h ↦ max_le (laurentGaussNorm_le fun n ↦ (h n).1)
      (laurentGaussNorm_le fun n ↦ (h n).2)⟩

/-- The endpoint maximum norm is ultrametric. -/
instance : IsUltrametricDist (ClosedAnnulusRing R r s) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm max_gaussNorm_add_le

/-- The norm of a Laurent monomial uses both endpoint weights. -/
@[simp]
theorem norm_monomial (n : ℤ) (c : R) :
    ‖(monomial n c : ClosedAnnulusRing R r s)‖ =
      max (‖c‖ * r ^ n) (‖c‖ * s ^ n) := by
  simp [norm_def, coe_monomial, laurentGaussNorm_single, hr.out.le, hs.out.le]

/-- The norm of the Laurent coordinate is the outer radius. -/
@[simp high]
theorem norm_monomial_one_one [NormOneClass R] (hrs : r ≤ s) :
    ‖(monomial 1 1 : ClosedAnnulusRing R r s)‖ = s := by
  simp only [norm_monomial, norm_one, one_mul, zpow_one, max_eq_right hrs]

/-- The norm of the inverse Laurent coordinate is the reciprocal of the inner radius. -/
@[simp high]
theorem norm_monomial_neg_one_one [NormOneClass R] (hrs : r ≤ s) :
    ‖(monomial (-1) 1 : ClosedAnnulusRing R r s)‖ = r⁻¹ := by
  simp only [norm_monomial, norm_one, one_mul, zpow_neg_one, max_eq_left (inv_anti₀ hr.out hrs)]

/-- The norm of one is one when this holds in the coefficient ring. -/
instance [NormOneClass R] : NormOneClass (ClosedAnnulusRing R r s) where
  norm_one := by
    rw [← monomial_zero_one, norm_monomial]
    simp

/-- Each coefficient map is uniformly continuous in the endpoint maximum norm. -/
theorem uniformContinuous_coeff (n : ℤ) :
    UniformContinuous fun f : ClosedAnnulusRing R r s ↦ (f : ℤ → R) n :=
  AddMonoidHomClass.uniformContinuous_of_bound (coeffAddHom n) (r ^ n)⁻¹ fun f ↦ by
    rw [coeffAddHom_apply, inv_mul_eq_div, le_div_iff₀ (zpow_pos hr.out n)]
    exact (norm_coeff_mul_zpow_le f n).1

omit [IsUltrametricDist R] [CompleteSpace R] in
/-- A uniform weighted limit of closed-annulus series still converges at both endpoints. -/
private theorem limit_mem (F : ℕ → ClosedAnnulusRing R r s) (a : ℤ → R)
    (hunif : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ n,
      ‖(F k : ℤ → R) n - a n‖ * max (r ^ n) (s ^ n) ≤ ε) :
    a ∈ closedAnnulusCoeff R r s := by
  have hw (n : ℤ) : 0 ≤ max (r ^ n) (s ^ n) := le_max_of_le_left (zpow_pos hr.out n).le
  have ha : Tendsto (fun n ↦ ‖a n‖ * max (r ^ n) (s ^ n)) cofinite (𝓝 0) := by
    apply tendsto_cofinite_zero_of_forall_tendsto_cofinite_zero_of_weighted_uniform_limit
      _ hw (fun k ↦ (F k : ℤ → R)) a _ hunif
    intro k
    simp_rw [mul_max_of_nonneg _ _ (norm_nonneg _)]
    simpa only [max_self] using
      (laurentConvergesAt_iff.1 (F k).coeff_mem.1).max (laurentConvergesAt_iff.1 (F k).coeff_mem.2)
  exact ⟨laurentConvergesAt_iff.2 (squeeze_zero
    (fun n ↦ mul_nonneg (norm_nonneg _) (zpow_pos hr.out n).le)
    (fun n ↦ mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)) ha),
    laurentConvergesAt_iff.2 (squeeze_zero
      (fun n ↦ mul_nonneg (norm_nonneg _) (zpow_pos hs.out n).le)
      (fun n ↦ mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)) ha)⟩

/-- Over a complete ultrametric normed ring, a closed annulus with positive endpoints is
complete for the endpoint maximum norm. -/
instance instCompleteSpace : CompleteSpace (ClosedAnnulusRing R r s) := by
  refine Metric.complete_of_cauchySeq_tendsto (X := ClosedAnnulusRing R r s) fun F hF ↦ ?_
  obtain ⟨a, hunif⟩ := exists_uniform_weighted_error_le
    (fun n : ℤ ↦ max (r ^ n) (s ^ n)) (fun k ↦ (F k : ℤ → R)) (by
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hF ε hε
      refine ⟨N, fun k hk l hl n ↦ ?_⟩
      have h := norm_coeff_mul_zpow_le (F k - F l) n
      simp only [coe_sub, Pi.sub_apply] at h
      rw [mul_max_of_nonneg _ _ (norm_nonneg _)]
      exact (max_le h.1 h.2).trans_lt ((dist_eq_norm _ _).symm.trans_lt (hN k hk l hl)))
  refine ⟨ofCoeffs a (limit_mem F a hunif), Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  refine (norm_le_iff.2 fun n ↦ ?_).trans_lt (half_lt_self hε)
  simp only [coe_sub, Pi.sub_apply]
  exact ⟨(mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)).trans (hN k hk n),
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)).trans (hN k hk n)⟩

/-- Truncate a closed-annulus series to a finite set of Laurent degrees. -/
noncomputable def truncFinset (f : ClosedAnnulusRing R r s) (S : Finset ℤ) :
    ClosedAnnulusRing R r s :=
  ∑ n ∈ S, monomial n ((f : ℤ → R) n)

/-- A finite truncation is the sum of the Laurent monomials in the chosen degrees. -/
theorem truncFinset_def (f : ClosedAnnulusRing R r s) (S : Finset ℤ) :
    truncFinset f S = ∑ n ∈ S, monomial n ((f : ℤ → R) n) := (rfl)

/-- Truncation retains exactly the coefficients in the chosen finite set. -/
@[simp]
theorem coe_truncFinset_apply (f : ClosedAnnulusRing R r s) (S : Finset ℤ) (n : ℤ) :
    (truncFinset f S : ℤ → R) n = if n ∈ S then (f : ℤ → R) n else 0 := by
  classical
  -- Bundle coefficient evaluation to apply `map_sum` before simplifying each monomial.
  change coeffAddHom n (∑ i ∈ S, monomial i ((f : ℤ → R) i)) = _
  simp [map_sum, Pi.single_apply]

/-- Truncation fixes a series exactly when the chosen degrees contain its support. -/
theorem truncFinset_eq_self_iff (f : ClosedAnnulusRing R r s) (S : Finset ℤ) :
    truncFinset f S = f ↔ Function.support (f : ℤ → R) ⊆ (S : Set ℤ) := by
  rw [Function.support_subset_iff']
  simp only [Finset.mem_coe]
  constructor
  · intro h n hn
    simpa [hn] using congrArg (fun g : ClosedAnnulusRing R r s ↦ (g : ℤ → R) n) h.symm
  · intro h
    ext n
    by_cases hn : n ∈ S <;> simp [hn, h]

/-- Successive truncations retain the degrees in both finite sets. -/
@[simp]
theorem truncFinset_truncFinset (f : ClosedAnnulusRing R r s) (S T : Finset ℤ) :
    (f.truncFinset S).truncFinset T = f.truncFinset (S ∩ T) := by
  ext n
  by_cases hn : n ∈ T <;> simp [hn]

/-- A truncation has finite Laurent support. -/
theorem finite_support_truncFinset (f : ClosedAnnulusRing R r s) (S : Finset ℤ) :
    (Function.support (truncFinset f S : ℤ → R)).Finite := by
  refine S.finite_toSet.subset fun n hn ↦ ?_
  have h : n ∈ S ∧ (f : ℤ → R) n ≠ 0 := by
    simpa only [Function.mem_support, coe_truncFinset_apply, ne_eq, ite_eq_right_iff,
      Classical.not_imp, not_not] using hn
  exact h.1

/-- Truncating a Laurent series converges in the maximum of the two endpoint Gauss norms. -/
theorem tendsto_truncFinset_atTop (f : ClosedAnnulusRing R r s) :
    Tendsto (truncFinset f) atTop (𝓝 f) := by
  classical
  refine (Metric.tendsto_atTop (u := truncFinset f)).2 fun ε hε ↦ ?_
  have hF : Tendsto (fun n ↦ max (‖(f : ℤ → R) n‖ * r ^ n) (‖(f : ℤ → R) n‖ * s ^ n))
      cofinite (𝓝 0) := by
    simpa only [max_self] using
      (laurentConvergesAt_iff.1 f.coeff_mem.1).max (laurentConvergesAt_iff.1 f.coeff_mem.2)
  have hbad := eventually_cofinite.1 (hF.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨hbad.toFinset, fun S hS ↦ ?_⟩
  rw [dist_eq_norm]
  refine (norm_le_iff.2 fun n ↦ ?_).trans_lt (half_lt_self hε)
  simp only [coe_sub, Pi.sub_apply, coe_truncFinset_apply]
  by_cases hn : n ∈ S
  · simp [hn, (half_pos hε).le]
  · have hsmall : max (‖(f : ℤ → R) n‖ * r ^ n)
        (‖(f : ℤ → R) n‖ * s ^ n) < ε / 2 := by
      by_contra h
      exact hn (hS (hbad.mem_toFinset.2 h))
    simpa only [ite_eq_right hn, zero_sub, norm_neg] using
      ⟨(le_max_left _ _).trans hsmall.le, (le_max_right _ _).trans hsmall.le⟩

/-- The Laurent monomials of a closed-annulus series sum to it in the endpoint maximum norm. -/
theorem hasSum_monomial (f : ClosedAnnulusRing R r s) :
    HasSum (fun n ↦ monomial n ((f : ℤ → R) n)) f :=
  (tendsto_truncFinset_atTop f).congr (truncFinset_def f)

/-- Laurent series with finite support are dense in the endpoint maximum norm. -/
theorem dense_finite_support :
    Dense {f : ClosedAnnulusRing R r s | (Function.support (f : ℤ → R)).Finite} := by
  intro f
  exact mem_closure_of_tendsto (tendsto_truncFinset_atTop f)
    (Filter.Eventually.of_forall fun S ↦ finite_support_truncFinset f S)

end ClosedAnnulusRing

namespace ClosedAnnulusRing

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
  {r s : ℝ} [hr : Fact (0 < r)] [hs : Fact (0 < s)]

/-- With commutative coefficients, Laurent Cauchy convolution makes closed-annulus series a
commutative ring. -/
noncomputable instance : CommRing (ClosedAnnulusRing R r s) :=
  coeffEquiv.commRing

/-- The algebra map embeds each scalar as a Laurent series concentrated in degree zero. -/
noncomputable instance : Algebra R (ClosedAnnulusRing R r s) :=
  Equiv.algebra R coeffEquiv

/-- The constant series associated to `c` has coefficient `c` in degree zero and zero elsewhere. -/
@[simp]
theorem coe_algebraMap (c : R) :
    (algebraMap R (ClosedAnnulusRing R r s) c : ℤ → R) = Pi.single 0 c :=
  IsConvolutionRing.coe_algebraMap (S := closedAnnulusCoeff R r s) c

@[simp]
theorem monomial_zero_left (c : R) :
    (monomial 0 c : ClosedAnnulusRing R r s) = algebraMap R (ClosedAnnulusRing R r s) c :=
  congrArg coeffEquiv.symm <|
    IsConvolutionRing.monomial_zero_left (S := closedAnnulusCoeff R r s) c

/-- Left multiplication by a constant multiplies the Laurent monomial's coefficient. -/
@[simp]
theorem algebraMap_mul_monomial (a : R) (n : ℤ) (b : R) :
    algebraMap R (ClosedAnnulusRing R r s) a * monomial n b = monomial n (a * b) :=
  congrArg coeffEquiv.symm <|
    IsConvolutionRing.algebraMap_mul_monomial (S := closedAnnulusCoeff R r s) a n b

/-- Right multiplication by a constant multiplies the Laurent monomial's coefficient. -/
@[simp]
theorem monomial_mul_algebraMap (n : ℤ) (a b : R) :
    monomial n a * algebraMap R (ClosedAnnulusRing R r s) b = monomial n (a * b) :=
  congrArg coeffEquiv.symm <|
    IsConvolutionRing.monomial_mul_algebraMap (S := closedAnnulusCoeff R r s) n a b

@[simp]
theorem coe_smul (c : R) (f : ClosedAnnulusRing R r s) :
    ((c • f : ClosedAnnulusRing R r s) : ℤ → R) = c • (f : ℤ → R) := (rfl)

/-- Evaluation at a Laurent degree as a continuous linear map on the closed annulus. -/
def coeffCLM (n : ℤ) : ClosedAnnulusRing R r s →L[R] R where
  __ := coeffAddHom n
  map_smul' c f := congrFun (coe_smul c f) n
  cont := (uniformContinuous_coeff n).continuous

@[simp]
theorem coeffCLM_apply (n : ℤ) (f : ClosedAnnulusRing R r s) :
    coeffCLM n f = (f : ℤ → R) n := (rfl)

@[simp]
theorem smul_monomial (c : R) (n : ℤ) (a : R) :
    c • (monomial n a : ClosedAnnulusRing R r s) = monomial n (c * a) :=
  congrArg coeffEquiv.symm <|
    IsConvolutionRing.smul_monomial (S := closedAnnulusCoeff R r s) c n a

/-- Convolution is commutative over commutative coefficients. -/
noncomputable instance instNormedCommRing : NormedCommRing (ClosedAnnulusRing R r s) :=
  { instNormedRing with mul_comm := mul_comm }

/-- The norm of a constant Laurent series is its coefficient norm. -/
@[simp]
theorem norm_algebraMap (c : R) : ‖algebraMap R (ClosedAnnulusRing R r s) c‖ = ‖c‖ := by
  rw [← monomial_zero_left, norm_monomial]
  simp

private noncomputable def monomialHom : Multiplicative ℤ →* ClosedAnnulusRing R r s where
  toFun n := monomial n.toAdd 1
  map_one' := by simp
  map_mul' _ _ := by simp

/-- The inclusion of Laurent polynomials into the closed annulus, evaluating the variable
at the degree-one monomial. -/
noncomputable def ofLaurentPolynomial : LaurentPolynomial R →ₐ[R] ClosedAnnulusRing R r s :=
  laurentEval (monomialHom.toHomUnits (.ofAdd 1))

/-- The Laurent-polynomial inclusion sends `T n` to the degree-`n` monomial. -/
@[simp]
theorem ofLaurentPolynomial_T (n : ℤ) :
    ofLaurentPolynomial (R := R) (r := r) (s := s) (LaurentPolynomial.T n) = monomial n 1 := by
  rw [ofLaurentPolynomial, laurentEval_T, ← map_zpow, MonoidHom.coe_toHomUnits]
  simp [monomialHom]

/-- The Laurent-polynomial inclusion preserves the coefficient family. -/
@[simp]
theorem coe_ofLaurentPolynomial (p : LaurentPolynomial R) :
    (ofLaurentPolynomial (r := r) (s := s) p : ℤ → R) = p.coeff := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coe_add, hp, hq, AddMonoidAlgebra.coeff_add,
      FunLike.coe_add]
  | C_mul_T n c =>
    rw [map_mul, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
    simp [Finsupp.coe_single]

/-- The inclusion of Laurent polynomials into the closed annulus is injective. -/
theorem ofLaurentPolynomial_injective :
    Function.Injective (ofLaurentPolynomial (R := R) (r := r) (s := s)) := by
  intro p q h
  apply LaurentPolynomial.ext fun n ↦ ?_
  simpa only [coe_ofLaurentPolynomial] using
    congrArg (fun f : ClosedAnnulusRing R r s ↦ (f : ℤ → R) n) h

/-- A closed-annulus series comes from a Laurent polynomial exactly when its support is finite. -/
theorem mem_range_ofLaurentPolynomial_iff {f : ClosedAnnulusRing R r s} :
    f ∈ (ofLaurentPolynomial (R := R) (r := r) (s := s)).range ↔
      (Function.support (f : ℤ → R)).Finite := by
  rw [AlgHom.mem_range]
  constructor
  · rintro ⟨p, rfl⟩
    rw [coe_ofLaurentPolynomial]
    exact p.coeff.hasFiniteSupport
  · intro hf
    refine ⟨AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite _ hf), ext fun n ↦ ?_⟩
    rw [coe_ofLaurentPolynomial, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.ofSupportFinite_coe]

/-- Laurent polynomials have dense image in the endpoint maximum norm. -/
theorem denseRange_ofLaurentPolynomial :
    DenseRange (ofLaurentPolynomial (R := R) (r := r) (s := s)) :=
  dense_finite_support.mono fun f hf ↦ (mem_range_ofLaurentPolynomial_iff (f := f)).2 hf

/-- Restrict a Laurent series to a smaller closed annulus, without changing coefficients. -/
noncomputable def restrict {r' s' : ℝ} (hrr' : r ≤ r') (hr's' : r' ≤ s') (hs's : s' ≤ s)
    [Fact (0 < r')] [Fact (0 < s')] :
    ClosedAnnulusRing R r s →ₐ[R] ClosedAnnulusRing R r' s' where
  toFun f := ofCoeffs f (closedAnnulusCoeff_le hr.out hrr' hr's' hs's f.coeff_mem)
  map_one' := ext (by simp)
  map_mul' _ _ := ext (by simp)
  map_zero' := ext (by simp)
  map_add' _ _ := ext (by simp)
  commutes' _ := ext (by simp)

/-- Restriction is the identity on Laurent coefficients. -/
@[simp]
theorem coe_restrict {r' s' : ℝ} (hrr' : r ≤ r') (hr's' : r' ≤ s') (hs's : s' ≤ s)
    [Fact (0 < r')] [Fact (0 < s')] (f : ClosedAnnulusRing R r s) :
    (restrict hrr' hr's' hs's f : ℤ → R) = (f : ℤ → R) := (rfl)

/-- Restriction commutes with truncation to any finite set of Laurent degrees. -/
@[simp]
theorem restrict_truncFinset {r' s' : ℝ} [Fact (0 < r')] [Fact (0 < s')]
    (hrr' : r ≤ r') (hr's' : r' ≤ s') (hs's : s' ≤ s) (f : ClosedAnnulusRing R r s)
    (S : Finset ℤ) :
    restrict hrr' hr's' hs's (f.truncFinset S) = (restrict hrr' hr's' hs's f).truncFinset S := by
  ext n
  simp only [coe_restrict, coe_truncFinset_apply]

/-- Restriction to a smaller annulus decreases the norm. -/
theorem norm_restrict_le {r' s' : ℝ} (hrr' : r ≤ r') (hr's' : r' ≤ s') (hs's : s' ≤ s)
    [Fact (0 < r')] [Fact (0 < s')] (f : ClosedAnnulusRing R r s) :
    ‖restrict hrr' hr's' hs's f‖ ≤ ‖f‖ := by
  rw [norm_def, coe_restrict, norm_def]
  exact max_le
    (laurentGaussNorm_le_max_endpoints f.coeff_mem.1.bddAbove f.coeff_mem.2.bddAbove hr.out hrr'
      (hr's'.trans hs's))
    (laurentGaussNorm_le_max_endpoints f.coeff_mem.1.bddAbove f.coeff_mem.2.bddAbove hr.out
      (hrr'.trans hr's') hs's)

/-- Restriction is continuous for the Banach norms. -/
theorem continuous_restrict {r' s' : ℝ} (hrr' : r ≤ r') (hr's' : r' ≤ s') (hs's : s' ≤ s)
    [Fact (0 < r')] [Fact (0 < s')] : Continuous (restrict (R := R) hrr' hr's' hs's) :=
  AddMonoidHomClass.continuous_of_bound (restrict (R := R) hrr' hr's' hs's) 1 fun f ↦ by
    simpa using norm_restrict_le hrr' hr's' hs's f

/-- Restriction is injective because it keeps all coefficients. -/
theorem restrict_injective {r' s' : ℝ} (hrr' : r ≤ r') (hr's' : r' ≤ s') (hs's : s' ≤ s)
    [Fact (0 < r')] [Fact (0 < s')] :
    Function.Injective (restrict (R := R) hrr' hr's' hs's) := fun _ _ h ↦
  ext fun n ↦ congrArg (fun f : ClosedAnnulusRing R r' s' ↦ (f : ℤ → R) n) h

/-- Restricting to the same annulus is the identity. -/
@[simp]
theorem restrict_refl (hrs : r ≤ s) :
    restrict (R := R) le_rfl hrs le_rfl = AlgHom.id R (ClosedAnnulusRing R r s) := by
  exact AlgHom.ext fun f ↦ ext fun n ↦ congrFun (coe_restrict le_rfl hrs le_rfl f) n

/-- Successive restrictions agree with restriction to the final annulus. -/
@[simp]
theorem restrict_comp_restrict {r' s' r'' s'' : ℝ}
    [Fact (0 < r')] [Fact (0 < s')] [Fact (0 < r'')] [Fact (0 < s'')]
    (hrr' : r ≤ r') (hr's' : r' ≤ s') (hs's : s' ≤ s)
    (hr'r'' : r' ≤ r'') (hr''s'' : r'' ≤ s'') (hs''s' : s'' ≤ s') :
    (restrict (R := R) hr'r'' hr''s'' hs''s').comp (restrict hrr' hr's' hs's) =
      restrict (hrr'.trans hr'r'') hr''s'' (hs''s'.trans hs's) := by
  apply AlgHom.ext
  intro f
  ext n
  simp only [AlgHom.coe_comp, Function.comp_apply, coe_restrict]

/-- Restriction preserves Laurent monomials. -/
@[simp]
theorem restrict_monomial {r' s' : ℝ} [Fact (0 < r')] [Fact (0 < s')]
    (hrr' : r ≤ r') (hr's' : r' ≤ s') (hs's : s' ≤ s) (n : ℤ) (c : R) :
    restrict hrr' hr's' hs's (monomial n c) = monomial n c := by
  ext k
  simp only [coe_restrict, coe_monomial]

/-- Restricting the Laurent-polynomial inclusion gives the inclusion on the smaller annulus. -/
@[simp]
theorem restrict_comp_ofLaurentPolynomial {r' s' : ℝ} [Fact (0 < r')] [Fact (0 < s')]
    (hrr' : r ≤ r') (hr's' : r' ≤ s') (hs's : s' ≤ s) :
    (restrict (R := R) hrr' hr's' hs's).comp ofLaurentPolynomial = ofLaurentPolynomial :=
  LaurentPolynomial.algHom_ext (by simp only [AlgHom.comp_apply, ofLaurentPolynomial_T,
    restrict_monomial])

/-- The range of closed-annulus restriction is dense since it contains every Laurent polynomial. -/
theorem denseRange_restrict {r' s' : ℝ} [Fact (0 < r')] [Fact (0 < s')]
    (hrr' : r ≤ r') (hr's' : r' ≤ s') (hs's : s' ≤ s) :
    DenseRange (restrict (R := R) hrr' hr's' hs's) := by
  apply DenseRange.of_comp (g := ofLaurentPolynomial (R := R) (r := r) (s := s))
  rw [← AlgHom.coe_comp, restrict_comp_ofLaurentPolynomial]
  exact denseRange_ofLaurentPolynomial

end ClosedAnnulusRing

namespace ClosedAnnulusRing

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {r s : ℝ} [hr : Fact (0 < r)] [hs : Fact (0 < s)]

/-- Over a complete ultrametric field the closed annulus is a Banach algebra. -/
noncomputable instance instNormedAlgebra : NormedAlgebra K (ClosedAnnulusRing K r s) where
  norm_smul_le c f := by
    simp only [norm_def, coe_smul]
    rw [mul_max_of_nonneg _ _ (norm_nonneg c)]
    exact max_le_max
      (laurentGaussNorm_smul_le hr.out.le f.coeff_mem.1.bddAbove c)
      (laurentGaussNorm_smul_le hs.out.le f.coeff_mem.2.bddAbove c)

/-! ### Evaluation at units of Banach algebras -/

section Lift

variable {B : Type*} [NormedRing B] [NormOneClass B] [NormedAlgebra K B] [IsUltrametricDist B]
  [CompleteSpace B]

omit hr hs [IsUltrametricDist K] [CompleteSpace K] [CompleteSpace B] [IsUltrametricDist B] in
/-- If `‖w‖ ≤ s` and `‖w⁻¹‖ ≤ r⁻¹`, then evaluating a term `c tⁿ` at `w` does not increase its
norm on the closed annulus. -/
private theorem norm_smul_units_zpow_le {w : Bˣ} (hw : ‖(w : B)‖ ≤ s) (hw' : ‖(↑w⁻¹ : B)‖ ≤ r⁻¹)
    (c : K) (n : ℤ) : ‖c • (↑(w ^ n) : B)‖ ≤ max (‖c‖ * r ^ n) (‖c‖ * s ^ n) := by
  rw [norm_smul, ← mul_max_of_nonneg _ _ (norm_nonneg c)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · refine le_max_of_le_right ?_
    simpa using (norm_pow_le _ k).trans (pow_le_pow_left₀ (norm_nonneg _) hw k)
  · refine le_max_of_le_left ?_
    simpa using (norm_pow_le _ k).trans (pow_le_pow_left₀ (norm_nonneg _) hw' k)

omit hr hs [IsUltrametricDist K] [CompleteSpace K] in
private theorem summable_smul_units_zpow {w : Bˣ} (hw : ‖(w : B)‖ ≤ s) (hw' : ‖(↑w⁻¹ : B)‖ ≤ r⁻¹)
    (f : ClosedAnnulusRing K r s) : Summable fun n : ℤ ↦ (f : ℤ → K) n • (↑(w ^ n) : B) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <|
    squeeze_zero_norm (fun n ↦ norm_smul_units_zpow_le hw hw' _ n) ?_
  simpa only [max_self] using
    (laurentConvergesAt_iff.1 f.coeff_mem.1).max (laurentConvergesAt_iff.1 f.coeff_mem.2)

/-- Evaluation at a unit, as a bounded linear map. -/
private noncomputable def liftCLM (w : Bˣ) (hw : ‖(w : B)‖ ≤ s) (hw' : ‖(↑w⁻¹ : B)‖ ≤ r⁻¹) :
    ClosedAnnulusRing K r s →L[K] B :=
  LinearMap.mkContinuous
    { toFun f := ∑' n : ℤ, (f : ℤ → K) n • (↑(w ^ n) : B)
      map_add' f g := by
        simp only [coe_add, Pi.add_apply, add_smul]
        exact (summable_smul_units_zpow hw hw' f).tsum_add (summable_smul_units_zpow hw hw' g)
      map_smul' c f := by
        simp only [coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (summable_smul_units_zpow hw hw' f).tsum_const_smul c } 1 fun f ↦ by
    rw [one_mul]
    exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg f) fun n ↦
      (norm_smul_units_zpow_le hw hw' _ n).trans (max_le_iff.2 (norm_coeff_mul_zpow_le f n))

private theorem liftCLM_ofLaurentPolynomial (w : Bˣ) (hw : ‖(w : B)‖ ≤ s)
    (hw' : ‖(↑w⁻¹ : B)‖ ≤ r⁻¹) (p : LaurentPolynomial K) :
    liftCLM w hw hw' (ofLaurentPolynomial (r := r) (s := s) p) = laurentEval w p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n c =>
    have h : liftCLM w hw hw' (ofLaurentPolynomial (r := r) (s := s)
        (LaurentPolynomial.C c * LaurentPolynomial.T n)) = c • (↑(w ^ n) : B) := by
      refine (tsum_eq_single n fun m hm ↦ ?_).trans ?_ <;>
        simp_all
    rw [h, map_mul, laurentEval_T, AlgHom.apply_laurentPolynomial_C, Algebra.smul_def]

/-- **The universal property of the closed annulus.** A unit `w` of a complete ultrametric
`K`-algebra `B` with `‖w‖ ≤ s` and `‖w⁻¹‖ ≤ r⁻¹` defines the evaluation `∑ₙ aₙ tⁿ ↦ ∑ₙ aₙ wⁿ` on
Laurent series converging on `r ≤ |t| ≤ s`. It is the unique continuous homomorphism of
`K`-algebras with `t ↦ w` (`TauCeti.ClosedAnnulusRing.algHom_ext`). -/
noncomputable def lift (w : Bˣ) (hw : ‖(w : B)‖ ≤ s) (hw' : ‖(↑w⁻¹ : B)‖ ≤ r⁻¹) :
    ClosedAnnulusRing K r s →ₐ[K] B :=
  AlgHom.ofLinearMap (liftCLM w hw hw').toLinearMap
    (by simpa using liftCLM_ofLaurentPolynomial (K := K) w hw hw' 1) fun f g ↦ by
      refine denseRange_ofLaurentPolynomial.induction_on₂
        (p := fun f g : ClosedAnnulusRing K r s ↦
          liftCLM w hw hw' (f * g) = liftCLM w hw hw' f * liftCLM w hw hw' g)
        (isClosed_eq (by fun_prop) (by fun_prop)) (fun p q ↦ ?_) f g
      rw [← map_mul (ofLaurentPolynomial (R := K) (r := r) (s := s)),
        liftCLM_ofLaurentPolynomial, liftCLM_ofLaurentPolynomial, liftCLM_ofLaurentPolynomial,
        map_mul]

variable (w : Bˣ) (hw : ‖(w : B)‖ ≤ s) (hw' : ‖(↑w⁻¹ : B)‖ ≤ r⁻¹)

/-- The value of a series at a unit is the sum of the values of its terms. -/
theorem hasSum_lift (f : ClosedAnnulusRing K r s) :
    HasSum (fun n : ℤ ↦ (f : ℤ → K) n • (↑(w ^ n) : B)) (lift w hw hw' f) :=
  (summable_smul_units_zpow hw hw' f).hasSum

/-- Evaluation at a unit sends `c tⁿ` to `c wⁿ`. -/
@[simp]
theorem lift_monomial (n : ℤ) (c : K) : lift w hw hw' (monomial n c) = c • (↑(w ^ n) : B) :=
  (hasSum_lift w hw hw' _).unique <| by
    simpa using hasSum_single (f := fun m : ℤ ↦
      ((monomial n c : ClosedAnnulusRing K r s) : ℤ → K) m • (↑(w ^ m) : B)) n
      fun m hm ↦ by simp [Pi.single_eq_of_ne hm]

/-- Evaluation at a unit does not increase the norm. -/
theorem norm_lift_le (f : ClosedAnnulusRing K r s) : ‖lift w hw hw' f‖ ≤ ‖f‖ :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg f) fun n ↦
    (norm_smul_units_zpow_le hw hw' _ n).trans (max_le_iff.2 (norm_coeff_mul_zpow_le f n))

theorem continuous_lift : Continuous (lift (K := K) w hw hw') :=
  (liftCLM w hw hw').continuous

omit [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] in
/-- Continuous `K`-algebra homomorphisms on a closed annulus agree when they agree at `t`. -/
theorem algHom_ext {F G : ClosedAnnulusRing K r s →ₐ[K] B} (hF : Continuous F) (hG : Continuous G)
    (h : F (monomial 1 1) = G (monomial 1 1)) : F = G := by
  have hp : F.comp ofLaurentPolynomial = G.comp ofLaurentPolynomial :=
    LaurentPolynomial.algHom_ext (by simpa using h)
  exact DFunLike.coe_injective <| denseRange_ofLaurentPolynomial.equalizer hF hG
    (congrArg DFunLike.coe hp)

end Lift

end ClosedAnnulusRing

namespace RobbaRing

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
  {r α β : ℝ} [hα : Fact (0 < α)] [hβ : Fact (0 < β)]

/-- Restrict a series on the open annulus `max 0 r < |t| < 1` to a compact subannulus
`[α, β]` in its interior. These maps give the compact windows of an open annular chart. -/
noncomputable def annulusToClosedAnnulus (hrα : r < α) (hαβ : α ≤ β) (hβ₁ : β < 1) :
    annulus R r →ₐ[R] ClosedAnnulusRing R α β where
  toFun f := ClosedAnnulusRing.ofCoeffs ((f : RobbaRing R) : ℤ → R)
    ⟨mem_annularCoeff.1 (mem_annulus.1 f.property) α hα.out hrα (hαβ.trans_lt hβ₁),
      mem_annularCoeff.1 (mem_annulus.1 f.property) β hβ.out (hrα.trans_le hαβ) hβ₁⟩
  map_one' := ClosedAnnulusRing.ext (by simp)
  map_mul' f g := ClosedAnnulusRing.ext (by
    intro n
    -- The restricted product uses the same coefficient convolution as the Robba product.
    change (((f * g : annulus R r) : RobbaRing R) : ℤ → R) n =
      (((f : RobbaRing R) : ℤ → R) ⋆ᵣ₊ ((g : RobbaRing R) : ℤ → R)) n
    rw [Subalgebra.coe_mul, IsConvolutionRing.coe_mul])
  map_zero' := ClosedAnnulusRing.ext (by simp)
  map_add' f g := ClosedAnnulusRing.ext fun n ↦ by
    simp only [Subalgebra.coe_add, Submodule.coe_add, ClosedAnnulusRing.coe_add]
  commutes' _ := ClosedAnnulusRing.ext (by simp)

/-- Compact-window restriction preserves the coefficient family of a Robba series. -/
@[simp]
theorem coe_annulusToClosedAnnulus (hrα : r < α) (hαβ : α ≤ β) (hβ₁ : β < 1)
    (f : annulus R r) :
    (annulusToClosedAnnulus hrα hαβ hβ₁ f : ℤ → R) = ((f : RobbaRing R) : ℤ → R) := (rfl)

/-- Restriction from an open annulus to a compact window preserves Laurent monomials. -/
@[simp]
theorem annulusToClosedAnnulus_monomial (hrα : r < α) (hαβ : α ≤ β) (hβ₁ : β < 1)
    (n : ℤ) (c : R) :
    annulusToClosedAnnulus hrα hαβ hβ₁ ⟨_, monomial_mem_annulus r n c⟩ =
      ClosedAnnulusRing.monomial n c := by
  apply ClosedAnnulusRing.ext
  simp only [coe_annulusToClosedAnnulus, IsConvolutionRing.coe_monomial,
    ClosedAnnulusRing.coe_monomial, implies_true]

/-- Restriction from an open annulus has dense range on each compact window. -/
theorem denseRange_annulusToClosedAnnulus (hrα : r < α) (hαβ : α ≤ β) (hβ₁ : β < 1) :
    DenseRange (annulusToClosedAnnulus (R := R) hrα hαβ hβ₁) := by
  let φ := annulusToClosedAnnulus (R := R) hrα hαβ hβ₁
  refine ClosedAnnulusRing.denseRange_ofLaurentPolynomial.mono ?_
  rintro _ ⟨p, rfl⟩
  apply (AlgHom.mem_range φ).mp
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using φ.range.add_mem hp hq
  | C_mul_T n c =>
    rw [map_mul, AlgHom.apply_laurentPolynomial_C, ClosedAnnulusRing.ofLaurentPolynomial_T,
      ClosedAnnulusRing.algebraMap_mul_monomial, mul_one]
    exact ⟨_, annulusToClosedAnnulus_monomial hrα hαβ hβ₁ n c⟩

/-- Restricting through a smaller open annulus gives the same map to a compact window. -/
@[simp]
theorem annulusToClosedAnnulus_comp_inclusion {s : ℝ} (hrs : r ≤ s) (hsα : s < α)
    (hαβ : α ≤ β) (hβ₁ : β < 1) :
    (annulusToClosedAnnulus (R := R) hsα hαβ hβ₁).comp
      (Subalgebra.inclusion (annulus_mono hrs)) =
        annulusToClosedAnnulus (hrs.trans_lt hsα) hαβ hβ₁ := by
  refine AlgHom.ext fun f ↦ ClosedAnnulusRing.ext fun n ↦ ?_
  simp only [AlgHom.comp_apply, coe_annulusToClosedAnnulus, Subalgebra.coe_inclusion]

/-- Restriction from an open annulus to a smaller compact window can be computed through
any intermediate compact window. -/
@[simp]
theorem restrict_comp_annulusToClosedAnnulus {α' β' : ℝ} [Fact (0 < α')] [Fact (0 < β')]
    (hrα : r < α) (hαβ : α ≤ β) (hβ₁ : β < 1)
    (hαα' : α ≤ α') (hα'β' : α' ≤ β') (hβ'β : β' ≤ β) :
    (ClosedAnnulusRing.restrict (R := R) hαα' hα'β' hβ'β).comp
      (annulusToClosedAnnulus hrα hαβ hβ₁) =
        annulusToClosedAnnulus (hrα.trans_le hαα') hα'β' (hβ'β.trans_lt hβ₁) := by
  refine AlgHom.ext fun f ↦ ClosedAnnulusRing.ext fun n ↦ ?_
  simp only [AlgHom.comp_apply, ClosedAnnulusRing.coe_restrict, coe_annulusToClosedAnnulus]

/-- Restricting an open annular chart to a compact window is injective. -/
theorem annulusToClosedAnnulus_injective (hrα : r < α) (hαβ : α ≤ β) (hβ₁ : β < 1) :
    Function.Injective (annulusToClosedAnnulus (R := R) hrα hαβ hβ₁) := by
  intro f g h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun F : ClosedAnnulusRing R α β ↦ (F : ℤ → R)) h

end RobbaRing

end TauCeti
