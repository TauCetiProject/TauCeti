/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.MvPowerSeries.Evaluation
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.Topology
import TauCeti.RingTheory.AdicCompletion.RingHom
import TauCeti.RingTheory.MvPowerSeries.Ideal.Basic
import TauCeti.Data.Finsupp.Weight

/-!
# Congruences, continuity and adic bounds for multivariate power-series evaluation

Evaluation preserves congruences of admissible arguments modulo any closed ideal
(`eval₂_sub_eval₂_mem`). Consequently, under a linear topology, a fixed series is continuous
in finitely many continuously varying admissible arguments (`continuous_eval₂_of_continuous`).
These results require no adic topology or common ideal of definition for the arguments.

For the adic bounds, let `S` carry the `I`-adic topology for an ideal `I`, and let `f` be a
multivariate power series evaluated at a family `a : σ → S` through a continuous coefficient
map `φ`. This file bounds the
value `eval₂ φ a f` by a power of `I`, in the three forms the estimate is used in: the value is
confined to `I ^ k` as soon as the arguments are and `φ` sends the constant term there, and the
confinement improves when its coefficient images vanish in low total degree or when `φ` sends every
coefficient into a power of `I`.

Three further results serve the same arguments from either side. Over finitely many variables a
pointwise topologically nilpotent family admits evaluation; arguments drawn from `I` satisfy
`MvPowerSeries.HasEval` in the first place, so that the value is defined at all; and the value is
congruent to the image of the constant term modulo `I`.

They are proved differently. `hasEval_of_finite_of_isTopologicallyNilpotent` does not use the
estimates above at all: over
finitely many variables the decay condition at infinity is vacuous, so topological nilpotence
of each argument is the whole content. `hasEval_of_mem` is its corollary, obtained by supplying
that nilpotence from membership in `I` through `IsAdic.isTopologicallyNilpotent_of_mem`.
`eval₂_sub_constantCoeff_mem` is the one that reduces to them — subtracting the constant term
kills the constant monomial and every surviving monomial carries an argument, so the difference
is the `k = 1` case of `eval₂_mem_pow` applied to `f - C (constantCoeff f)`.

The three bounds have the same one-line mechanism. `MvPowerSeries.hasSum_eval₂` writes the value
as the sum of its monomial values `φ (coeff d f) * ∏ s, a s ^ d s`; each such monomial is checked
to lie in the relevant power of `I`; and the sum of a family inside `I ^ n` stays inside `I ^ n`
because `I ^ n` is closed (`IsAdic.isClosed_pow`) and `tsum_mem` applies. The three statements
differ only in which power the monomial estimate produces.

Three hypotheses of the source turn out to be unnecessary. Nothing asks for `I` to be maximal or
for `S` to be local, only that the topology be `I`-adic, so the results are stated for an
arbitrary ideal; the coefficient map is an arbitrary continuous `φ : R →+* S` rather than the
identity, since `MvPowerSeries.hasSum_eval₂` is already stated at that generality; and the index
type need not be finite, because the summation argument uses only the `Tendsto a cofinite (𝓝 0)`
already carried by `HasEval`. Taking `I` to be `IsLocalRing.maximalIdeal S` and `φ` to be
`RingHom.id S` recovers the source statements.

Finally, evaluation reaches every element of a complete ring once the arguments generate `I` and
the coefficients reach every class modulo `I`. Through the discrete topology on the coefficients and
the `I`-adic topology on the target, this gives surjective ring homomorphisms from power series
rings onto `I`-adically complete rings, stated without any topology. This is how a complete local
ring containing a field becomes a quotient of a power series ring over a coefficient field.

Finiteness of `σ` makes the decay condition of `HasEval` vacuous in
`hasEval_of_finite_of_isTopologicallyNilpotent`, and `hasEval_of_mem` inherits it from there.
In `continuous_eval₂_of_continuous` it instead permits choosing a common neighbourhood for
all arguments.

The companion module `TauCeti.RingTheory.MvPowerSeries.Evaluation.IdealBounds` gives
`MvPowerSeries.eval₂_sub_constantCoeff_mem_of_finite` and `MvPowerSeries.eval₂_mem_of_finite`.
These finite-variable bounds apply to arbitrary ideals, including nonclosed ideals, without
an adic topology hypothesis.

## Main results

* `MvPowerSeries.eval₂_sub_eval₂_mem` : congruent evaluation points have congruent values modulo
  any closed ideal.
* `MvPowerSeries.continuous_eval₂_of_continuous` : evaluation of a fixed series is continuous
  in any finite continuous family of admissible arguments.
* `MvPowerSeries.eval₂_mem_pow` : arguments in `I ^ k`, and a constant term whose image under
  `φ` lies in `I ^ k`, confine the value to `I ^ k`.
* `MvPowerSeries.eval₂_mem_pow_mul` : if the coefficient images vanish below total degree `c`,
  evaluation at arguments in `I ^ j` takes values in `I ^ (c * j)`.
* `MvPowerSeries.eval₂_mem_pow_add_mul` : if moreover `φ` sends every coefficient into `I ^ k`,
  the value lies in `I ^ (k + c * j)`.
* `MvPowerSeries.hasEval_of_finite_of_isTopologicallyNilpotent` : finitely many topologically
  nilpotent arguments are an
  admissible evaluation point.
* `MvPowerSeries.hasEval_finTwo` : in particular, so is a pair of topologically nilpotent
  arguments.
* `MvPowerSeries.hasEval_of_mem` : a family of finitely many arguments drawn from `I` is an
  admissible evaluation point.
* `MvPowerSeries.eval₂_sub_constantCoeff_mem` : the value and the image of the constant term
  differ by an element of `I`.
* `MvPowerSeries.eval₂_zero` : evaluation sends `0` to `0`, with no hypothesis.
* `MvPowerSeries.eval₂_eq_of_tendsto` : the value is the limit, when there is one, of the
  evaluations of polynomials tending to the series coefficientwise.
* `MvPowerSeries.eval₂_C_X` : evaluating at the variables through `MvPowerSeries.C` is the
  identity, for any Hausdorff uniform coefficient ring.
* `MvPowerSeries.isTopologicallyNilpotent_eval₂_iff` : the value is topologically nilpotent
  exactly when the image of the constant term is.
* `MvPowerSeries.surjective_of_mk_comp_C_surjective` : in finitely many variables, a ring
  homomorphism out of a power series ring is surjective once its constants reach every class
  modulo the images of the variables, for which the target is Hausdorff.
* `MvPowerSeries.eval₂_surjective` : evaluation at finitely many generators of `I` is surjective
  onto a complete ring when the coefficients reach every class modulo `I`.
* `MvPowerSeries.ringHom_ext_of_mem` : in finitely many variables, ring homomorphisms from a power
  series ring to an adically Hausdorff ring, sending the variables into the ideal, are determined
  by their values on constants and variables.
* `MvPowerSeries.algHom_ext_of_mem` : the same for `O`-algebra maps out of `O⟦X_i⟧`, which are
  determined by their values on the variables.
* `MvPowerSeries.adicEval₂Hom` : evaluation at finitely many elements of `I` in an `I`-adically
  complete ring, as a ring homomorphism whose statement involves no topology. It is the only ring
  homomorphism with its values on constants and variables (`MvPowerSeries.eq_adicEval₂Hom`), and it
  is compatible with ring homomorphisms of the target (`MvPowerSeries.comp_adicEval₂Hom`) and with
  renaming the variables (`MvPowerSeries.adicEval₂Hom_comp_rename`).
* `MvPowerSeries.exists_ringHom_of_isAdicComplete` : a ring homomorphism `A →+* R` into an
  `I`-adically complete ring and finitely many elements of `I` extend to a ring homomorphism
  `MvPowerSeries σ A →+* R` sending the variables to them.
* `MvPowerSeries.exists_algHom_of_isAdicComplete` : the same for an `I`-adically complete
  `O`-algebra, with an `O`-algebra map out of `O⟦X_i⟧`.
* `MvPowerSeries.exists_surjective_ringHom_of_isAdicComplete` : the same as a statement about
  `I`-adically complete rings: a ring homomorphism `A →+* R` reaching every class modulo `I` and
  finitely many generators of `I` extend to a surjection `MvPowerSeries σ A →+* R`.

## Provenance

Adapted from Michael Stoll's `EllipticCurves` (`github.com/MichaelStollBayreuth/EllipticCurves`,
Apache-2.0) at commit `66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e`, file
`EllipticCurves/WeierstrassFormalGroup/Eval.lean`, where the three bounds are
`ChabautyColeman.MvPSeries.eval_mem_maximalIdeal_pow`, `..._pow_mul` and `..._pow_add_mul`, and
`EllipticCurves/Mathlib/Chabauty/MvPSeries.lean`, where `hasEval_of_mem` carries the same name and
`eval₂_sub_constantCoeff_mem` is `ChabautyColeman.MvPSeries.eval_sub_constantCoeff_mem`. That
development evaluates through its own `ChabautyColeman.MvPSeries.eval`, which is by definition
`MvPowerSeries.eval₂ (RingHom.id _)`; the wrapper is dropped here and the statements are made
directly about Mathlib's `MvPowerSeries.eval₂`, as are the generalisations noted above. The
monomial estimates and the closed-ideal summation argument are the source's, as is the
`HasEval` construction. The congruence modulo `I` is not: the source proves it from the
`hasSum` expansion directly, whereas here it is the `k = 1` case of `eval₂_mem_pow` applied to
`f - C (constantCoeff f)`, which is shorter and needs no finiteness of `σ`.

The surjectivity results are not from that source. Their proof is the successive approximation
argument of Mathlib's `surjective_of_mk_map_comp_surjective`, applied to the power series ring,
which is complete for the ideal of its variables; compare the proof of the Cohen structure theorem
in [Stacks Project, Tag 032A](https://stacks.math.columbia.edu/tag/032A).
-/

public section

namespace MvPowerSeries

open scoped WithPiTopology

/-- Evaluation sends `0` to `0`, at any family and with no hypothesis: `0` is a polynomial. -/
@[simp]
theorem eval₂_zero {σ R S : Type*} [CommRing R] [UniformSpace R] [CommRing S] [UniformSpace S]
    (φ : R →+* S) (a : σ → S) : eval₂ φ a (0 : MvPowerSeries σ R) = 0 := by
  simpa using eval₂_coe φ a 0

/-- The evaluation of a multivariate power series `f` is the limit, when there is one, of the
evaluations of polynomials tending to `f` coefficientwise. -/
theorem eval₂_eq_of_tendsto {σ R S : Type*} [CommRing R] [UniformSpace R] [CommRing S]
    [UniformSpace S] [T2Space S] {φ : R →+* S} {a : σ → S} {f : MvPowerSeries σ R} {s : S}
    (h : Filter.Tendsto (MvPolynomial.eval₂ φ a)
      (Filter.comap MvPolynomial.toMvPowerSeries (nhds f)) (nhds s)) :
    eval₂ φ a f = s := by
  by_cases hf : ∃ p : MvPolynomial σ R, (p : MvPowerSeries σ R) = f
  · -- At a polynomial `p`, the filter is above `pure p`, so the limit is the value at `p`.
    obtain ⟨p, rfl⟩ := hf
    rw [eval₂_coe]
    refine tendsto_nhds_unique (tendsto_pure_nhds _ p) (h.mono_left ?_)
    exact Filter.map_le_iff_le_comap.1 ((Filter.map_pure _ _).trans_le (pure_le_nhds _))
  · -- Otherwise `eval₂` is the extension by density from polynomials. The uniformity on
    -- polynomials behind that extension is a private Mathlib instance, induced from power series;
    -- instance search cannot find it, so the same uniformity is provided locally.
    rw [eval₂, dite_eq_right hf]
    let : UniformSpace (MvPolynomial σ R) := .comap MvPolynomial.toMvPowerSeries inferInstance
    exact MvPolynomial.toMvPowerSeries_isDenseInducing.extend_eq_of_tendsto h

/-- For a Hausdorff uniform ring `R`, evaluating a multivariate power series `f` at the variables
through `MvPowerSeries.C`, with `MvPowerSeries σ R` carrying the coefficientwise topology, recovers
`f`. The ring `R` need not be complete or a topological ring. -/
@[simp]
theorem eval₂_C_X {σ R : Type*} [CommRing R] [UniformSpace R] [T2Space R]
    (f : MvPowerSeries σ R) : eval₂ C X f = f := by
  -- On polynomials, evaluation at the variables through `C` is the inclusion.
  have hcoe : MvPolynomial.eval₂ (C : R →+* MvPowerSeries σ R) X =
      MvPolynomial.toMvPowerSeries := by
    funext p
    have := MvPolynomial.hom_eval₂ p MvPolynomial.C
      (MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := R)) MvPolynomial.X
    rw [MvPolynomial.eval₂_eta, MvPolynomial.coeToMvPowerSeries.ringHom_apply] at this
    rw [this]
    congr 1
    · ext r : 1
      exact (MvPolynomial.coe_C r).symm
    · ext s : 1
      exact (MvPolynomial.coe_X s).symm
  exact eval₂_eq_of_tendsto (hcoe ▸ Filter.tendsto_comap)

section Eval

variable {σ : Type*}
variable {R : Type*} [CommRing R] [UniformSpace R] [IsTopologicalSemiring R] [IsUniformAddGroup R]
variable {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [CompleteSpace S]
    [T2Space S]

section LinearTopology

variable [IsTopologicalRing S] [IsLinearTopology S S] {φ : R →+* S} {a : σ → S} {I : Ideal S}

/-- Evaluation preserves congruences between admissible arguments modulo a closed ideal.
The variable type need not be finite. -/
theorem eval₂_sub_eval₂_mem (hφ : Continuous φ) (ha : HasEval a) {b : σ → S}
    (hb : HasEval b) (hI : IsClosed (I : Set S)) (hab : ∀ i, a i - b i ∈ I)
    (f : MvPowerSeries σ R) : eval₂ φ a f - eval₂ φ b f ∈ I := by
  classical
  have hs := (hasSum_eval₂ hφ ha f).sub (hasSum_eval₂ hφ hb f)
  rw [← hs.tsum_eq]
  apply tsum_mem hI
  intro d
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, sub_eq_zero]
  simp only [map_mul, Finsupp.prod, map_prod, map_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Ideal.Quotient.eq.mpr (hab i)]

/-- A fixed power series is continuous in finitely many continuously varying admissible
arguments. No common ideal of definition for these arguments is required. -/
theorem continuous_eval₂_of_continuous [Finite σ] {X : Type*} [TopologicalSpace X]
    (hφ : Continuous φ) {a : X → σ → S} (ha : ∀ i, Continuous (fun x ↦ a x i))
    (heval : ∀ x, HasEval (a x)) (f : MvPowerSeries σ R) :
    Continuous (fun x ↦ eval₂ φ (a x) f) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_sub_nhds_zero_iff.mp
  apply (IsLinearTopology.hasBasis_open_ideal (R := S)).tendsto_right_iff.mpr
  intro I hI
  have hargs : ∀ᶠ y in nhds x, ∀ i, a y i - a x i ∈ I := by
    apply Filter.eventually_all.mpr
    intro i
    have hzero : Filter.Tendsto (fun y ↦ a y i - a x i) (nhds x) (nhds 0) := by
      simpa only [sub_self] using ((ha i).continuousAt (x := x)).sub_const (a x i)
    exact hzero.eventually (hI.mem_nhds I.zero_mem)
  filter_upwards [hargs] with y hy
  exact eval₂_sub_eval₂_mem hφ (heval y) (heval x)
    (I.toAddSubgroup.isClosed_of_isOpen hI) hy f

end LinearTopology

section AdicBounds

variable {φ : R →+* S} {a : σ → S} {I : Ideal S}

/-- **The value lies in `I ^ k` when the arguments do and `φ` sends the constant term there.**
Every monomial of positive degree already carries an argument, hence a factor from `I ^ k`; the
constant monomial is covered by the hypothesis on the image of the constant term. -/
theorem eval₂_mem_pow (hφ : Continuous φ) (ha : HasEval a) (hI : IsAdic I) {k : ℕ}
    (hmem : ∀ i, a i ∈ I ^ k) (f : MvPowerSeries σ R)
    (hcc : φ (constantCoeff f) ∈ I ^ k) :
    eval₂ φ a f ∈ I ^ k := by
  classical
  have : IsTopologicalRing S := hI ▸ I.nonarchimedean.toIsTopologicalRing
  have := hI.isLinearTopology
  have htot := hasSum_eval₂ hφ ha f
  have hval : ∀ d : σ →₀ ℕ, φ (coeff d f) * d.prod (fun s e ↦ a s ^ e) ∈ I ^ k := by
    intro d
    rcases eq_or_ne d 0 with rfl | hd
    · simpa using hcc
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
      rw [Finsupp.prod, ← Finset.prod_erase_mul _ _ hi]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
        (Ideal.pow_mem_of_mem _ (hmem i) _
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))))
  have hsum := tsum_mem (hI.isClosed_pow k) hval
  rwa [htot.tsum_eq] at hsum

/-- **Small coefficient images improve the bound.** If `φ` kills the coefficients below total degree
`c` and sends every coefficient of `f` into `I ^ k`, evaluation at arguments of `I ^ j` lies in
`I ^ (k + c * j)`. -/
theorem eval₂_mem_pow_add_mul (hφ : Continuous φ) (ha : HasEval a) (hI : IsAdic I) {j c k : ℕ}
    (hmem : ∀ i, a i ∈ I ^ j) (f : MvPowerSeries σ R)
    (hcoeff : ∀ d : σ →₀ ℕ, φ (coeff d f) ∈ I ^ k)
    (hlow : ∀ d : σ →₀ ℕ, d.degree < c → φ (coeff d f) = 0) :
    eval₂ φ a f ∈ I ^ (k + c * j) := by
  classical
  have : IsTopologicalRing S := hI ▸ I.nonarchimedean.toIsTopologicalRing
  have := hI.isLinearTopology
  have htot := hasSum_eval₂ hφ ha f
  have hval : ∀ d : σ →₀ ℕ, φ (coeff d f) * d.prod (fun s e ↦ a s ^ e) ∈ I ^ (k + c * j) := by
    intro d
    rcases lt_or_ge d.degree c with hlt | hge
    · rw [hlow d hlt, zero_mul]
      exact zero_mem _
    · rw [pow_add]
      apply Ideal.mul_mem_mul (hcoeff d)
      apply Ideal.pow_le_pow_right (Nat.mul_le_mul_right j hge)
      have h : d.prod (fun s e ↦ a s ^ e) ∈ (I ^ j) ^ d.degree := by
        rw [← Finsupp.prod_pow_eq_pow_degree]
        exact Ideal.prod_mem_prod fun s _ ↦ Ideal.pow_mem_pow (hmem s) (d s)
      rwa [← pow_mul, Nat.mul_comm] at h
  have hsum := tsum_mem (hI.isClosed_pow (k + c * j)) hval
  rwa [htot.tsum_eq] at hsum

/-- **If the coefficient images vanish below total degree `c`, evaluation at arguments of
`I ^ j` takes values in `I ^ (c * j)`.** -/
theorem eval₂_mem_pow_mul (hφ : Continuous φ) (ha : HasEval a) (hI : IsAdic I) {j c : ℕ}
    (hmem : ∀ i, a i ∈ I ^ j) (f : MvPowerSeries σ R)
    (hcoeff : ∀ d : σ →₀ ℕ, d.degree < c → φ (coeff d f) = 0) :
    eval₂ φ a f ∈ I ^ (c * j) := by
  simpa using eval₂_mem_pow_add_mul (k := 0) hφ ha hI hmem f (fun _ ↦ by simp) hcoeff

/-- **The value differs from the image of the constant term by an element of `I`.** Equivalently,
for arguments drawn from `I` the value of `f` is congruent to the image of its constant term
modulo `I`. -/
theorem eval₂_sub_constantCoeff_mem (hφ : Continuous φ) (ha : HasEval a)
    (hI : IsAdic I) (hmem : ∀ i, a i ∈ I) (f : MvPowerSeries σ R) :
    eval₂ φ a f - φ (constantCoeff f) ∈ I := by
  have : IsTopologicalRing S := hI ▸ I.nonarchimedean.toIsTopologicalRing
  have := hI.isLinearTopology
  have key := eval₂_mem_pow (k := 1) hφ ha hI (by simpa using hmem)
    (f - C (constantCoeff f)) (by simp)
  rw [pow_one] at key
  -- `eval₂ φ a` is not syntactically a bundled hom, so additivity is taken through `eval₂Hom`.
  have hsplit : eval₂ φ a (f - C (constantCoeff f)) = eval₂ φ a f - φ (constantCoeff f) := by
    rw [← coe_eval₂Hom hφ ha, map_sub, coe_eval₂Hom hφ ha, eval₂_C]
  rwa [hsplit] at key

end AdicBounds

variable [IsTopologicalRing S] [IsLinearTopology S S] {φ : R →+* S} {a : σ → S}

/-- **A value is topologically nilpotent exactly when the image of the constant term is.** Every
monomial of positive degree carries a topologically nilpotent argument, so the value differs from
`φ (constantCoeff f)` by a topologically nilpotent element. In particular a series without
constant term takes topologically nilpotent values. -/
theorem isTopologicallyNilpotent_eval₂_iff (hφ : Continuous φ) (ha : HasEval a)
    (f : MvPowerSeries σ R) :
    IsTopologicallyNilpotent (eval₂ φ a f) ↔ IsTopologicallyNilpotent (φ (constantCoeff f)) := by
  -- The part of `f` without constant term is topologically nilpotent for the product topology,
  -- and evaluation is a continuous ring hom.
  have hg : IsTopologicallyNilpotent (eval₂ φ a (f - C (constantCoeff f))) := by
    rw [← coe_eval₂Hom hφ ha]
    exact IsTopologicallyNilpotent.map (by rw [coe_eval₂Hom]; exact continuous_eval₂ hφ ha)
      (WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (by simp))
  have hsplit : eval₂ φ a f = φ (constantCoeff f) + eval₂ φ a (f - C (constantCoeff f)) := by
    rw [← coe_eval₂Hom hφ ha, map_sub, coe_eval₂Hom hφ ha, eval₂_C, add_sub_cancel]
  simp_rw [← IsTopologicallyNilpotent.mem_topologicalNilradical_iff] at hg ⊢
  rw [hsplit, Ideal.add_mem_iff_left _ hg]

end Eval

section HasEval

-- Neither result below needs the uniform structure the evaluation bounds require: `HasEval` is
-- a condition on a topological ring alone.
variable {σ : Type*} {S : Type*} [CommRing S] [TopologicalSpace S] {a : σ → S} {I : Ideal S}

/-- **Finitely many topologically nilpotent arguments can be substituted into a power series.**
Over finitely many variables the decay condition `HasEval` asks for at infinity is vacuous, so
pointwise topological nilpotence is the whole of it. -/
theorem hasEval_of_finite_of_isTopologicallyNilpotent [Finite σ]
    (h : ∀ i, IsTopologicallyNilpotent (a i)) : HasEval a where
  hpow := h
  tendsto_zero := by simp [Filter.cofinite_eq_bot]

/-- **Two topologically nilpotent arguments can be substituted into a power series in two
variables.** -/
theorem hasEval_finTwo {x y : S} (hx : IsTopologicallyNilpotent x)
    (hy : IsTopologicallyNilpotent y) : HasEval ![x, y] :=
  hasEval_of_finite_of_isTopologicallyNilpotent fun s ↦ by fin_cases s <;> assumption

/-- **A family drawn from an adic ideal can be substituted into a power series.** For an index
type with finitely many variables, lying in `I` is the only condition the arguments need: it
already gives them the `HasEval` property that evaluation requires. -/
theorem hasEval_of_mem [Finite σ] (hI : IsAdic I) (hmem : ∀ i, a i ∈ I) : HasEval a :=
  hasEval_of_finite_of_isTopologicallyNilpotent fun s ↦ hI.isTopologicallyNilpotent_of_mem (hmem s)

end HasEval

section Surjective

/-- **Homomorphisms out of a power series ring are surjective once the constants are, modulo the
variables.** In finitely many variables, let `f : MvPowerSeries σ A →+* B` be such that `B` is
Hausdorff for the ideal `J` generated by the images of the variables. If every class of `B ⧸ J`
is the image of a constant, then `f` is surjective. -/
theorem surjective_of_mk_comp_C_surjective {σ A B : Type*} [Finite σ] [CommRing A] [CommRing B]
    {f : MvPowerSeries σ A →+* B} (hJ : IsHausdorff (Ideal.span (Set.range (f ∘ X))) B)
    (hC : Function.Surjective
      ((Ideal.Quotient.mk (Ideal.span (Set.range (f ∘ X)))).comp (f.comp C))) :
    Function.Surjective f := by
  -- The ideal of the variables, for which the power series ring is complete, maps onto `J`.
  have hmap : (Ideal.span (Set.range X)).map f = Ideal.span (Set.range (f ∘ X)) := by
    rw [Ideal.map_span, ← Set.range_comp]
  have : IsHausdorff ((Ideal.span (Set.range X)).map f) B := hmap ▸ hJ
  refine surjective_of_mk_map_comp_surjective (I := Ideal.span (Set.range X)) f ?_
  rw [hmap]
  intro y
  obtain ⟨a, ha⟩ := hC y
  exact ⟨C a, ha⟩

variable {σ : Type*}
variable {R : Type*} [CommRing R] [UniformSpace R] [IsTopologicalSemiring R] [IsUniformAddGroup R]
variable {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [CompleteSpace S]
    [T2Space S]
variable {φ : R →+* S} {a : σ → S} {I : Ideal S}

/-- **Evaluation onto an adically complete ring.** Let `S` carry the `I`-adic topology, for which
it is complete and Hausdorff. If finitely many arguments generate `I` and every class of `S ⧸ I`
is the image of a coefficient, then every element of `S` is the value of a power series. -/
theorem eval₂_surjective [Finite σ] (hφ : Continuous φ) (hI : IsAdic I)
    (hspan : Ideal.span (Set.range a) = I)
    (hres : Function.Surjective ((Ideal.Quotient.mk I).comp φ)) :
    Function.Surjective (eval₂ φ a : MvPowerSeries σ R → S) := by
  have : IsTopologicalRing S := hI ▸ I.nonarchimedean.toIsTopologicalRing
  have := hI.isLinearTopology
  have ha : HasEval a := hasEval_of_mem hI fun i ↦ hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  have hX : eval₂Hom hφ ha ∘ X = a := funext fun i ↦ by simp [coe_eval₂Hom, eval₂_X]
  have hC : (eval₂Hom hφ ha).comp C = φ := by
    ext r
    simp [coe_eval₂Hom, eval₂_C]
  rw [← coe_eval₂Hom hφ ha]
  refine surjective_of_mk_comp_C_surjective ?_ ?_
  · rw [hX, hspan]
    exact hI.isHausdorff_iff.mpr ‹_›
  · rwa [hX, hspan, hC]

end Surjective

/-- **Homomorphisms out of a power series ring are determined by the constants and the variables**,
in finitely many variables, when the target is Hausdorff for an ideal containing the images of the
variables. -/
theorem ringHom_ext_of_mem {σ R S : Type*} [Finite σ] [CommRing R] [CommRing S] {J : Ideal S}
    [IsHausdorff J S] {φ ψ : MvPowerSeries σ R →+* S} (hC : φ.comp C = ψ.comp C)
    (hX : ∀ i, φ (X i) = ψ (X i)) (hJ : ∀ i, φ (X i) ∈ J) : φ = ψ :=
  -- Polynomials are dense for the ideal of the variables, and the two maps agree on them.
  IsHausdorff.ringHom_ext_of_forall_exists_sub_mem_pow
    (ι := MvPolynomial.coeToMvPowerSeries.ringHom) (I := Ideal.span (Set.range X)) (J := J)
    (fun n f ↦ ⟨truncTotal n f, by simpa using sub_truncTotal_mem_pow_span_range_X n f⟩)
    (Ideal.span_le.mpr (Set.range_subset_iff.mpr hJ))
    (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ Ideal.mem_comap.mpr (hX i ▸ hJ i)))
    (MvPolynomial.ringHom_ext (fun r ↦ by simpa using congr($hC r)) fun i ↦ by simpa using hX i)

/-- In finitely many variables, `O`-algebra maps from `O⟦X_i⟧` to an `O`-algebra that is Hausdorff
for an ideal `J` are determined by the images of the variables, once these lie in `J`. -/
theorem algHom_ext_of_mem {σ O B : Type*} [Finite σ] [CommRing O] [CommRing B] [Algebra O B]
    {J : Ideal B} [IsHausdorff J B] {φ ψ : MvPowerSeries σ O →ₐ[O] B}
    (hX : ∀ i, φ (X i) = ψ (X i)) (hJ : ∀ i, φ (X i) ∈ J) : φ = ψ := by
  refine AlgHom.toRingHom_injective (ringHom_ext_of_mem (RingHom.ext fun r ↦ ?_) hX hJ)
  have hr : (C r : MvPowerSeries σ O) = algebraMap O _ r := by
    rw [algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, hr, AlgHom.commutes]

section AdicComplete

variable {σ A R S : Type*} [Finite σ] [CommRing A] [CommRing R] [CommRing S]

/-- **Evaluation of power series in an adically complete ring.** For `R` complete for the `I`-adic
filtration, `φ : A →+* R` and a finite family `x` of elements of `I`, the ring homomorphism
`MvPowerSeries σ A →+* R` sending `∑ a_d X ^ d` to the `I`-adically convergent sum
`∑ φ(a_d) ∏ i, x i ^ d i`. It is characterized by `C a ↦ φ a` and `X i ↦ x i`
(`MvPowerSeries.eq_adicEval₂Hom`). It is `MvPowerSeries.eval₂Hom` for the discrete topology on `A`
and the `I`-adic topology on `R`; no topology appears in its statement. -/
noncomputable def adicEval₂Hom (φ : A →+* R) (I : Ideal R) [IsAdicComplete I R] {x : σ → R}
    (hx : ∀ i, x i ∈ I) : MvPowerSeries σ A →+* R :=
  letI : WithIdeal R := ⟨I⟩
  letI : UniformSpace A := ⊥
  -- The topology that `WithIdeal` puts on `R` is by definition `I.adicTopology`.
  have hI : IsAdic I := rfl
  haveI : CompleteSpace R := (hI.isAdicComplete_iff.mp ‹_›).1
  haveI : T2Space R := (hI.isAdicComplete_iff.mp ‹_›).2
  eval₂Hom (φ := φ) continuous_of_discreteTopology (hasEval_of_mem hI hx)

variable (φ : A →+* R) (I : Ideal R) [IsAdicComplete I R] {x : σ → R} (hx : ∀ i, x i ∈ I)

/-- Evaluation in an adically complete ring sends `C a` to `φ a`. -/
@[simp]
theorem adicEval₂Hom_C (a : A) : adicEval₂Hom φ I hx (C a) = φ a := by
  simp [adicEval₂Hom, coe_eval₂Hom, eval₂_C]

/-- Evaluation in an adically complete ring restricts to `φ` on the constants. -/
theorem adicEval₂Hom_comp_C : (adicEval₂Hom φ I hx).comp C = φ :=
  RingHom.ext (adicEval₂Hom_C φ I hx)

/-- Evaluation in an adically complete ring at `x` sends `X i` to `x i`. -/
@[simp]
theorem adicEval₂Hom_X (i : σ) : adicEval₂Hom φ I hx (X i) = x i := by
  simp [adicEval₂Hom, coe_eval₂Hom, eval₂_X]

/-- On polynomials, evaluation in an adically complete ring is polynomial evaluation. -/
@[simp]
theorem adicEval₂Hom_coe (f : MvPolynomial σ A) :
    adicEval₂Hom φ I hx (f : MvPowerSeries σ A) = f.eval₂ φ x := by
  simp [adicEval₂Hom, coe_eval₂Hom]

/-- **Uniqueness of evaluation.** A ring homomorphism `MvPowerSeries σ A →+* R` restricting to `φ`
on the constants and sending each `X i` to `x i ∈ I` is evaluation at `x`. No continuity is
assumed. -/
theorem eq_adicEval₂Hom {ψ : MvPowerSeries σ A →+* R} (hC : ψ.comp C = φ)
    (hX : ∀ i, ψ (X i) = x i) : ψ = adicEval₂Hom φ I hx :=
  ringHom_ext_of_mem (J := I) (by rw [hC, adicEval₂Hom_comp_C])
    (fun i ↦ by rw [hX, adicEval₂Hom_X]) fun i ↦ hX i ▸ hx i

/-- Evaluation commutes with ring homomorphisms: for `ψ : R →+* S` with `S` complete for the
`J`-adic filtration and `ψ (x i) ∈ J`, applying `ψ` to the value at `x` along `φ` is the value at
`ψ ∘ x` along `ψ.comp φ`. No compatibility of `ψ` with `I` and `J` is needed. -/
theorem comp_adicEval₂Hom (ψ : R →+* S) (J : Ideal S) [IsAdicComplete J S]
    (hψ : ∀ i, (ψ ∘ x) i ∈ J) :
    ψ.comp (adicEval₂Hom φ I hx) = adicEval₂Hom (ψ.comp φ) J hψ :=
  eq_adicEval₂Hom _ J hψ (by rw [RingHom.comp_assoc, adicEval₂Hom_comp_C])
    fun i ↦ by rw [RingHom.comp_apply, adicEval₂Hom_X, Function.comp_apply]

/-- Renaming the variables along `e` and then evaluating at `x` is evaluating at `x ∘ e`. -/
theorem adicEval₂Hom_comp_rename {τ : Type*} [Finite τ] (e : τ → σ) :
    (adicEval₂Hom φ I hx).comp (rename e : MvPowerSeries τ A →ₐ[A] MvPowerSeries σ A).toRingHom =
      adicEval₂Hom (x := x ∘ e) φ I fun i ↦ hx (e i) :=
  eq_adicEval₂Hom _ _ _ (by ext a; simp) fun i ↦ by simp

end AdicComplete

/-- **Power series rings map to adically complete rings.** Let `R` be `I`-adically complete, let
`s : A →+* R` be a ring homomorphism, and let `x` be a finite family of elements of `I`. Then there
is a ring homomorphism `MvPowerSeries σ A →+* R` that restricts to `s` on constants and sends each
variable `X i` to `x i`. -/
theorem exists_ringHom_of_isAdicComplete {σ A R : Type*} [Finite σ] [CommRing A] [CommRing R]
    {I : Ideal R} [IsAdicComplete I R] (s : A →+* R) {x : σ → R} (hx : ∀ i, x i ∈ I) :
    ∃ φ : MvPowerSeries σ A →+* R, φ.comp C = s ∧ ∀ i, φ (X i) = x i :=
  ⟨adicEval₂Hom s I hx, adicEval₂Hom_comp_C s I hx, adicEval₂Hom_X s I hx⟩

/-- **Power series rings map to adically complete algebras.** Let `R` be an `O`-algebra that is
`I`-adically complete and let `x` be a finite family of elements of `I`. Then there is an
`O`-algebra map `MvPowerSeries σ O →ₐ[O] R` sending each variable `X i` to `x i`. -/
theorem exists_algHom_of_isAdicComplete {σ O R : Type*} [Finite σ] [CommRing O] [CommRing R]
    [Algebra O R] {I : Ideal R} [IsAdicComplete I R] {x : σ → R} (hx : ∀ i, x i ∈ I) :
    ∃ φ : MvPowerSeries σ O →ₐ[O] R, ∀ i, φ (X i) = x i := by
  obtain ⟨φ, hC, hX⟩ := exists_ringHom_of_isAdicComplete (I := I) (algebraMap O R) hx
  refine ⟨AlgHom.mk' φ fun r f ↦ ?_, hX⟩
  rw [smul_eq_C_mul, map_mul, ← RingHom.comp_apply, hC, Algebra.smul_def]

/-- **Power series rings map onto adically complete rings.** Let `R` be `I`-adically complete, let
`s : A →+* R` reach every class of `R ⧸ I`, and let a finite family `x` generate `I`. Then there
is a surjective ring homomorphism `MvPowerSeries σ A →+* R` that restricts to `s` on constants and
sends each variable `X i` to `x i`. -/
theorem exists_surjective_ringHom_of_isAdicComplete {σ A R : Type*} [Finite σ] [CommRing A]
    [CommRing R] {I : Ideal R} [IsAdicComplete I R] (s : A →+* R)
    (hs : Function.Surjective ((Ideal.Quotient.mk I).comp s)) (x : σ → R)
    (hx : Ideal.span (Set.range x) = I) :
    ∃ φ : MvPowerSeries σ A →+* R, Function.Surjective φ ∧ φ.comp C = s ∧ ∀ i, φ (X i) = x i := by
  obtain ⟨φ, hφC, hφX⟩ := exists_ringHom_of_isAdicComplete (I := I) s fun i ↦
    hx ▸ Ideal.subset_span (Set.mem_range_self i)
  have hrange : φ ∘ X = x := funext hφX
  refine ⟨φ, surjective_of_mk_comp_C_surjective ?_ ?_, hφC, hφX⟩
  · rw [hrange, hx]
    infer_instance
  · rwa [hrange, hx, hφC]

end MvPowerSeries
