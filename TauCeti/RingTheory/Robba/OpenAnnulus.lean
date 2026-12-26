/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Robba.ClosedAnnulus
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Order.Interval.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Topology.Algebra.Nonarchimedean.Lattice
import TauCeti.Topology.Algebra.Nonarchimedean.Pi
import TauCeti.Topology.Algebra.Ring.Basic

/-!
# Fréchet topology of an open annulus

The index `r < 1` gives a nonempty interval of positive radii `max r 0 < ρ < 1`.
`OpenAnnulusRing` transports its algebra from `RobbaRing.annulus` and carries the uniformity
induced by its compact-window restrictions. Over a complete ultrametric normed field, the
compact-window Gauss seminorms give the chart its Fréchet topology. The coefficient map is
uniformly continuous into the pointwise product by `OpenAnnulusRing.uniformContinuous_coeff`
and `uniformContinuous_pi`. Use `OpenAnnulusRing.tendsto_iff` for convergence in the Gauss
topology. A homomorphism of coefficient rings that preserves convergence induces
`OpenAnnulusRing.map`. Rational endpoints suffice to induce the uniformity. The cofinality
proof follows the closed-disc argument in
`TauCeti.PowerSeries.GaussFamily.isUniformInducing_restrictSubfamily`, using restriction of
closed annuli to control both Laurent tails.

## References

* M. Lazard, *Les zéros des fonctions analytiques d'une variable sur un corps valué complet*,
  Publ. Math. IHÉS 14 (1962), §2, (2.1)–(2.6).
* K. S. Kedlaya, *Slope filtrations revisited*, Doc. Math. 10 (2005), Definition 2.4.2
  and Remark 2.4.3.
-/

public section

open Filter Topology Uniformity
open scoped DiscreteConvolution

namespace TauCeti

open RobbaRing

/-- A nonempty compact radius interval inside the open annulus `max r 0 < |t| < 1`. -/
abbrev AnnulusWindow (r : Set.Iio (1 : ℝ)) :=
  NonemptyInterval (Set.Ioo (max (r : ℝ) 0) 1)

namespace AnnulusWindow

variable {r : Set.Iio (1 : ℝ)}

/-- Every open annulus has a compact window. -/
instance : Nonempty (AnnulusWindow r) := by
  obtain ⟨ρ, hρ⟩ := Set.nonempty_Ioo.mpr (max_lt r.property zero_lt_one)
  exact ⟨NonemptyInterval.pure ⟨ρ, hρ⟩⟩

instance (w : AnnulusWindow r) : Fact (0 < (w.fst : ℝ)) :=
  ⟨(le_max_right _ _).trans_lt w.fst.property.1⟩

instance (w : AnnulusWindow r) : Fact (0 < (w.snd : ℝ)) :=
  ⟨(le_max_right _ _).trans_lt w.snd.property.1⟩

/-- The window's lower endpoint lies strictly above the chart's inner radius. -/
theorem inner_lt (w : AnnulusWindow r) : (r : ℝ) < (w.fst : ℝ) :=
  (le_max_left _ _).trans_lt w.fst.property.1

end AnnulusWindow

/-- The open Robba annular algebra with its compact-window Gauss topology.
The sole datum is a series from the corresponding Robba annular subalgebra. -/
structure OpenAnnulusRing (R : Type*) [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
    (r : Set.Iio (1 : ℝ)) where
  /-- The underlying series on the open annulus. -/
  toAnnulus : annulus R r

namespace OpenAnnulusRing

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
  {r : Set.Iio (1 : ℝ)}

private def annulusEquiv : OpenAnnulusRing R r ≃ annulus R r where
  toFun := toAnnulus
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

@[no_expose]
noncomputable instance : CommRing (OpenAnnulusRing R r) :=
  Equiv.commRing annulusEquiv

@[no_expose]
noncomputable instance : Algebra R (OpenAnnulusRing R r) :=
  Equiv.algebra R annulusEquiv

/-- The algebra of the open chart is the existing annular subalgebra of the Robba ring. -/
noncomputable def toAnnulusAlgEquiv : OpenAnnulusRing R r ≃ₐ[R] annulus R r :=
  Equiv.algEquiv R (annulusEquiv (R := R) (r := r))

-- Keep the bundled equivalence head available to `map_add`, `map_mul`, and the generic
-- simp lemmas for equality of images.
theorem toAnnulusAlgEquiv_apply (f : OpenAnnulusRing R r) :
    toAnnulusAlgEquiv f = f.toAnnulus := (rfl)

theorem toAnnulusAlgEquiv_symm_apply (f : annulus R r) :
    toAnnulusAlgEquiv.symm f = mk f := (rfl)

/-- View an open-annulus series as its Laurent coefficient family. -/
instance : CoeOut (OpenAnnulusRing R r) (ℤ → R) :=
  ⟨fun f ↦ ((f.toAnnulus : RobbaRing R) : ℤ → R)⟩

@[simp]
theorem coe_mk (f : annulus R r) : ((mk f : OpenAnnulusRing R r) : ℤ → R) =
    ((f : RobbaRing R) : ℤ → R) := (rfl)

@[simp]
theorem coe_zero : ((0 : OpenAnnulusRing R r) : ℤ → R) = 0 := (rfl)

/-- The Laurent monomial with coefficient `c` in degree `n`. -/
def monomial (n : ℤ) (c : R) : OpenAnnulusRing R r :=
  ⟨⟨IsConvolutionRing.monomial n c, monomial_mem_annulus r n c⟩⟩

@[simp]
theorem coe_monomial (n : ℤ) (c : R) :
    ((monomial n c : OpenAnnulusRing R r) : ℤ → R) = Pi.single n c :=
  IsConvolutionRing.coe_monomial (S := robbaCoeff R) n c

@[simp]
theorem coe_add (f g : OpenAnnulusRing R r) :
    ((f + g : OpenAnnulusRing R r) : ℤ → R) = (f : ℤ → R) + (g : ℤ → R) := (rfl)

@[simp]
theorem coe_neg (f : OpenAnnulusRing R r) :
    ((-f : OpenAnnulusRing R r) : ℤ → R) = -(f : ℤ → R) := (rfl)

@[simp]
theorem coe_sub (f g : OpenAnnulusRing R r) :
    ((f - g : OpenAnnulusRing R r) : ℤ → R) = (f : ℤ → R) - (g : ℤ → R) := (rfl)

@[simp]
theorem coe_smul (c : R) (f : OpenAnnulusRing R r) :
    ((c • f : OpenAnnulusRing R r) : ℤ → R) = c • (f : ℤ → R) := (rfl)

/-- Multiplication of open-annulus series is Laurent Cauchy convolution. -/
@[simp]
theorem coe_mul (f g : OpenAnnulusRing R r) :
    ((f * g : OpenAnnulusRing R r) : ℤ → R) = (f : ℤ → R) ⋆ᵣ₊ (g : ℤ → R) :=
  IsConvolutionRing.coe_mul (f.toAnnulus : RobbaRing R) (g.toAnnulus : RobbaRing R)

@[simp]
theorem coe_algebraMap (c : R) :
    (algebraMap R (OpenAnnulusRing R r) c : ℤ → R) = Pi.single 0 c :=
  IsConvolutionRing.coe_algebraMap (S := robbaCoeff R) c

@[simp]
theorem coe_one : ((1 : OpenAnnulusRing R r) : ℤ → R) = Pi.single 0 1 := (rfl)

@[ext]
theorem ext {f g : OpenAnnulusRing R r} (h : ∀ n : ℤ, (f : ℤ → R) n = (g : ℤ → R) n) :
    f = g :=
  toAnnulusAlgEquiv.injective (Subtype.ext (Subtype.ext (funext h)))

/-- Construct an open-annulus series from Laurent coefficients converging at every chart radius. -/
def ofCoeffs (a : ℤ → R) (ha : a ∈ annularCoeff R r) : OpenAnnulusRing R r :=
  ⟨⟨⟨a, annularCoeff_le_robbaCoeff r.property ha⟩, mem_annulus.mpr ha⟩⟩

@[simp]
theorem coe_ofCoeffs (a : ℤ → R) (ha : a ∈ annularCoeff R r) :
    (ofCoeffs a ha : ℤ → R) = a := (rfl)

/-- The coefficients of a chart series converge at every radius in the open annulus. -/
theorem coeff_mem (f : OpenAnnulusRing R r) : (f : ℤ → R) ∈ annularCoeff R r :=
  mem_annulus.mp f.toAnnulus.property

/-- The coefficients of a chart series tend to zero at `-∞`. -/
theorem tendsto_coeff_atBot (f : OpenAnnulusRing R r) : Tendsto (f : ℤ → R) atBot (𝓝 0) :=
  tendsto_atBot_of_mem_robbaCoeff (annularCoeff_le_robbaCoeff r.property f.coeff_mem)

/-- Reconstructing an open-annulus series from its Laurent coefficients recovers the series. -/
@[simp]
theorem ofCoeffs_coe (f : OpenAnnulusRing R r) : ofCoeffs (f : ℤ → R) f.coeff_mem = f := (rfl)

@[simp]
theorem monomial_zero_right (n : ℤ) : (monomial n 0 : OpenAnnulusRing R r) = 0 := by
  ext j
  simp

@[simp]
theorem monomial_zero_left (c : R) :
    (monomial 0 c : OpenAnnulusRing R r) = algebraMap R _ c := by
  ext j
  simp

/-- Laurent monomial multiplication adds degrees and multiplies coefficients. -/
@[simp]
theorem monomial_mul_monomial (m n : ℤ) (a b : R) :
    (monomial m a * monomial n b : OpenAnnulusRing R r) = monomial (m + n) (a * b) :=
  toAnnulusAlgEquiv.injective (Subtype.ext
    (IsConvolutionRing.monomial_mul_monomial (S := robbaCoeff R) m n a b))

/-- The coefficients of a product are convergent convolution sums. -/
theorem hasSum_coeff_mul (f g : OpenAnnulusRing R r) (n : ℤ) :
    HasSum (fun y ↦ (f : ℤ → R) (n - y) * (g : ℤ → R) y)
      (((f * g : OpenAnnulusRing R r) : ℤ → R) n) :=
  IsConvolutionRing.hasSum_coeff_mul (f.toAnnulus : RobbaRing R) (g.toAnnulus : RobbaRing R) n

/-- Multiplication by `c tᵐ` shifts the coefficients by `m` and multiplies them by `c`. -/
@[simp↓]
theorem coe_monomial_mul_apply (m : ℤ) (c : R) (f : OpenAnnulusRing R r) (n : ℤ) :
    ((monomial m c * f : OpenAnnulusRing R r) : ℤ → R) n = c * (f : ℤ → R) (n - m) :=
  IsConvolutionRing.coe_monomial_mul_apply (S := robbaCoeff R) m c (f.toAnnulus : RobbaRing R) n

/-- Raising a Laurent monomial to a natural power multiplies its degree by the exponent. -/
@[simp]
theorem monomial_pow (m : ℤ) (a : R) (k : ℕ) :
    (monomial m a : OpenAnnulusRing R r) ^ k = monomial (k * m) (a ^ k) :=
  toAnnulusAlgEquiv.injective <| Subtype.ext <| by
    rw [map_pow]
    exact IsConvolutionRing.monomial_pow (S := robbaCoeff R) m a k

/-- Evaluation at a Laurent degree as an additive homomorphism. -/
def coeffAddHom (n : ℤ) : OpenAnnulusRing R r →+ R where
  toFun f := (f : ℤ → R) n
  map_zero' := (rfl)
  map_add' _ _ := (rfl)

@[simp]
theorem coeffAddHom_apply (n : ℤ) (f : OpenAnnulusRing R r) :
    coeffAddHom n f = (f : ℤ → R) n := (rfl)

@[simp]
theorem coe_sum {ι : Type*} (S : Finset ι) (f : ι → OpenAnnulusRing R r) :
    ((∑ i ∈ S, f i : OpenAnnulusRing R r) : ℤ → R) = ∑ i ∈ S, (f i : ℤ → R) := by
  let coeLinearMap := (robbaCoeff R).subtype.comp
    ((annulus R r).val.toLinearMap.comp (toAnnulusAlgEquiv (R := R) (r := r)).toLinearMap)
  exact map_sum coeLinearMap f S

section Map

variable {S T : Type*} [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]
  [NormedCommRing T] [IsUltrametricDist T] [CompleteSpace T] {s t : Set.Iio (1 : ℝ)}

/-- **Change of coefficients.** A ring homomorphism `σ : R →+* S` that carries the series
converging on `r < |t| < 1` to series converging on `s < |t| < 1` induces the ring homomorphism
`∑ aₙ tⁿ ↦ ∑ σ(aₙ) tⁿ`. Such a `σ` is continuous (`continuous_of_comp_mem_annularCoeff`). By
`mem_annularCoeff_of_norm_le`, every norm-nonincreasing `σ` qualifies for `r = s`. -/
def map (σ : R →+* S) (h : ∀ a ∈ annularCoeff R r, ⇑σ ∘ a ∈ annularCoeff S s) :
    OpenAnnulusRing R r →+* OpenAnnulusRing S s where
  toFun f := ofCoeffs (⇑σ ∘ (f : ℤ → R)) (h _ f.coeff_mem)
  map_zero' := by ext n; simp
  map_one' := by ext n; simp [Pi.single_apply, apply_ite σ]
  map_add' f g := by ext n; simp
  map_mul' f g := by
    ext n
    refine ((hasSum_coeff_mul f g n).map σ
      (continuous_of_comp_mem_annularCoeff s.property σ.toAddMonoidHom h)).unique ?_
    simpa only [Function.comp_def, map_mul, coe_ofCoeffs] using
      hasSum_coeff_mul (ofCoeffs _ (h _ f.coeff_mem)) (ofCoeffs _ (h _ g.coeff_mem)) n

variable {σ : R →+* S} {h : ∀ a ∈ annularCoeff R r, ⇑σ ∘ a ∈ annularCoeff S s}

@[simp]
theorem coe_map (f : OpenAnnulusRing R r) :
    (map σ h f : ℤ → S) = ⇑σ ∘ (f : ℤ → R) := (rfl)

@[simp]
theorem map_monomial (n : ℤ) (c : R) :
    map σ h (monomial n c) = monomial n (σ c) := by
  ext m
  simp [Pi.single_apply, apply_ite σ]

@[simp]
theorem map_algebraMap (c : R) :
    map σ h (algebraMap R _ c) = algebraMap S _ (σ c) := by
  rw [← monomial_zero_left, map_monomial, monomial_zero_left]

@[simp]
theorem map_id : map (r := r) (RingHom.id R) (fun _ ha ↦ ha) =
    RingHom.id (OpenAnnulusRing R r) :=
  RingHom.ext fun f ↦ ext fun n ↦ by simp

/-- Two successive changes of coefficients are the change of coefficients along the composite. -/
@[simp]
theorem map_map {τ : S →+* T} {h' : ∀ a ∈ annularCoeff S s, ⇑τ ∘ a ∈ annularCoeff T t}
    (f : OpenAnnulusRing R r) :
    map τ h' (map σ h f) = map (τ.comp σ) (fun a ha ↦ h' _ (h a ha)) f :=
  ext fun n ↦ by simp

theorem map_comp_map {τ : S →+* T}
    {h' : ∀ a ∈ annularCoeff S s, ⇑τ ∘ a ∈ annularCoeff T t} :
    (map τ h').comp (map σ h) =
      map (τ.comp σ) (fun a ha ↦ h' _ (h a ha)) :=
  RingHom.ext map_map

end Map

/-- Restriction to a smaller open annulus preserves the Laurent series. -/
noncomputable def restrict {s : Set.Iio (1 : ℝ)} (hrs : r ≤ s) :
    OpenAnnulusRing R r →ₐ[R] OpenAnnulusRing R s :=
  toAnnulusAlgEquiv.symm.toAlgHom.comp
    ((Subalgebra.inclusion (annulus_mono hrs)).comp toAnnulusAlgEquiv.toAlgHom)

/-- Open-chart restriction agrees with inclusion of the underlying Robba annular subalgebras. -/
@[simp]
theorem toAnnulus_restrict {s : Set.Iio (1 : ℝ)} (hrs : r ≤ s) (f : OpenAnnulusRing R r) :
    (restrict hrs f).toAnnulus = Subalgebra.inclusion (annulus_mono hrs) f.toAnnulus := (rfl)

/-- Restriction to a smaller open annulus leaves the coefficients unchanged. -/
theorem coe_restrict {s : Set.Iio (1 : ℝ)} (hrs : r ≤ s) (f : OpenAnnulusRing R r) :
    (restrict hrs f : ℤ → R) = (f : ℤ → R) := (rfl)

/-- Open-chart restriction preserves each Laurent monomial. -/
@[simp]
theorem restrict_monomial {s : Set.Iio (1 : ℝ)} (hrs : r ≤ s) (n : ℤ) (c : R) :
    restrict (R := R) hrs (monomial n c) = monomial n c := by
  ext j
  simp

/-- Restriction to a smaller open annulus is injective. -/
theorem restrict_injective {s : Set.Iio (1 : ℝ)} (hrs : r ≤ s) :
    Function.Injective (restrict (R := R) hrs) :=
  toAnnulusAlgEquiv.symm.injective.comp
    ((Subalgebra.inclusion_injective (annulus_mono hrs)).comp toAnnulusAlgEquiv.injective)

@[simp]
theorem restrict_refl :
    restrict (R := R) (le_refl r) = AlgHom.id R (OpenAnnulusRing R r) :=
  AlgHom.ext fun f ↦ ext fun n ↦ congrFun (coe_restrict (le_refl r) f) n

@[simp]
theorem restrict_comp_restrict {s t : Set.Iio (1 : ℝ)} (hrs : r ≤ s) (hst : s ≤ t) :
    (restrict (R := R) hst).comp (restrict hrs) = restrict (hrs.trans hst) := by
  refine AlgHom.ext fun f ↦ ext fun n ↦ ?_
  simp only [AlgHom.comp_apply, coe_restrict]

/-- Restriction of an open-annulus series to a compact window. -/
noncomputable def restrictToClosedAnnulus {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    (hrα : (r : ℝ) < α) (hαβ : α ≤ β) (hβ₁ : β < 1) :
    OpenAnnulusRing R r →ₐ[R] ClosedAnnulusRing R α β :=
  (annulusToClosedAnnulus hrα hαβ hβ₁).comp toAnnulusAlgEquiv.toAlgHom

@[simp]
theorem coe_restrictToClosedAnnulus {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    (hrα : (r : ℝ) < α) (hαβ : α ≤ β) (hβ₁ : β < 1) (f : OpenAnnulusRing R r) :
    (restrictToClosedAnnulus hrα hαβ hβ₁ f : ℤ → R) = (f : ℤ → R) :=
  coe_annulusToClosedAnnulus hrα hαβ hβ₁ f.toAnnulus

@[simp]
theorem restrictToClosedAnnulus_monomial {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    (hrα : (r : ℝ) < α) (hαβ : α ≤ β) (hβ₁ : β < 1) (n : ℤ) (c : R) :
    restrictToClosedAnnulus hrα hαβ hβ₁ (monomial n c) = ClosedAnnulusRing.monomial n c :=
  annulusToClosedAnnulus_monomial hrα hαβ hβ₁ n c

/-- Compact-window restriction is injective because it preserves every Laurent coefficient. -/
theorem restrictToClosedAnnulus_injective {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    (hrα : (r : ℝ) < α) (hαβ : α ≤ β) (hβ₁ : β < 1) :
    Function.Injective (restrictToClosedAnnulus (R := R) hrα hαβ hβ₁) :=
  (annulusToClosedAnnulus_injective hrα hαβ hβ₁).comp toAnnulusAlgEquiv.injective

/-- Restricting through a smaller open chart gives the same compact-window restriction. -/
@[simp]
theorem restrictToClosedAnnulus_comp_restrict {s : Set.Iio (1 : ℝ)} {α β : ℝ}
    [Fact (0 < α)] [Fact (0 < β)] (hrs : r ≤ s) (hsα : (s : ℝ) < α) (hαβ : α ≤ β) (hβ₁ : β < 1) :
    (restrictToClosedAnnulus (R := R) hsα hαβ hβ₁).comp (restrict hrs) =
      restrictToClosedAnnulus ((show (r : ℝ) ≤ (s : ℝ) from hrs).trans_lt hsα) hαβ hβ₁ := by
  refine AlgHom.ext fun f ↦ ?_
  exact DFunLike.congr_fun (annulusToClosedAnnulus_comp_inclusion hrs hsα hαβ hβ₁) f.toAnnulus

/-- Restricting through a larger compact window gives the same compact-window restriction. -/
@[simp]
theorem _root_.TauCeti.ClosedAnnulusRing.restrict_comp_restrictToClosedAnnulus {α β α' β' : ℝ}
    [Fact (0 < α)] [Fact (0 < β)] [Fact (0 < α')] [Fact (0 < β')]
    (hrα : (r : ℝ) < α) (hαβ : α ≤ β) (hβ₁ : β < 1) (hαα' : α ≤ α')
    (hα'β' : α' ≤ β') (hβ'β : β' ≤ β) :
    (ClosedAnnulusRing.restrict (R := R) hαα' hα'β' hβ'β).comp
      (restrictToClosedAnnulus hrα hαβ hβ₁) =
        restrictToClosedAnnulus (hrα.trans_le hαα') hα'β' (hβ'β.trans_lt hβ₁) := by
  refine AlgHom.ext fun f ↦ ?_
  exact DFunLike.congr_fun
    (restrict_comp_annulusToClosedAnnulus hrα hαβ hβ₁ hαα' hα'β' hβ'β) f.toAnnulus

/-- The algebra homomorphism collecting all compact-window restrictions of an open chart. -/
noncomputable def restrictFamily :
    OpenAnnulusRing R r →ₐ[R] (w : AnnulusWindow r) → ClosedAnnulusRing R w.fst w.snd :=
  AlgHom.pi fun w ↦ restrictToClosedAnnulus w.inner_lt w.fst_le_snd w.snd.property.2

@[simp]
theorem restrictFamily_apply (f : OpenAnnulusRing R r) (w : AnnulusWindow r) :
    restrictFamily f w = restrictToClosedAnnulus w.inner_lt w.fst_le_snd w.snd.property.2 f :=
  (rfl)

/-- The chart's uniformity is induced by the compact-window Gauss norms. -/
noncomputable instance instUniformSpaceAnnulus : UniformSpace (OpenAnnulusRing R r) :=
  UniformSpace.comap restrictFamily inferInstance

/-- The compact-window restrictions induce the uniformity of the chart. -/
theorem isUniformInducing_restrictFamily :
    IsUniformInducing (restrictFamily (R := R) (r := r)) :=
  isUniformInducing_iff_uniformSpace.mpr (rfl)

/-- Restriction from an open annulus to a compact window is uniformly continuous. -/
theorem uniformContinuous_restrictToClosedAnnulus {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    (hrα : (r : ℝ) < α) (hαβ : α ≤ β) (hβ₁ : β < 1) :
    UniformContinuous (restrictToClosedAnnulus (R := R) hrα hαβ hβ₁) := by
  let w : AnnulusWindow r := ⟨⟨⟨α, max_lt hrα Fact.out, hαβ.trans_lt hβ₁⟩,
    ⟨β, max_lt (hrα.trans_le hαβ) Fact.out, hβ₁⟩⟩, hαβ⟩
  have hw : (fun f : OpenAnnulusRing R r ↦ restrictFamily f w) =
      restrictToClosedAnnulus (R := R) hrα hαβ hβ₁ :=
    funext fun f ↦ restrictFamily_apply f w
  rw [← hw]
  exact (uniformContinuous_pi.mp isUniformInducing_restrictFamily.uniformContinuous) w

/-- Uniform continuity into the open chart can be checked on every compact window. -/
theorem uniformContinuous_iff {X : Type*} [UniformSpace X]
    {f : X → OpenAnnulusRing R r} :
    UniformContinuous f ↔ ∀ w : AnnulusWindow r,
      UniformContinuous (fun x ↦ restrictFamily (f x) w) :=
  isUniformInducing_restrictFamily.uniformContinuous_iff.trans uniformContinuous_pi

/-- Continuity into the open chart can be checked on every compact window. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X]
    {f : X → OpenAnnulusRing R r} :
    Continuous f ↔ ∀ w : AnnulusWindow r, Continuous (fun x ↦ restrictFamily (f x) w) :=
  isUniformInducing_restrictFamily.isInducing.continuous_iff.trans continuous_pi_iff

/-- Restriction to a smaller open annulus is uniformly continuous. -/
theorem uniformContinuous_restrict {s : Set.Iio (1 : ℝ)} (hrs : r ≤ s) :
    UniformContinuous (restrict (R := R) hrs) := by
  refine uniformContinuous_iff.mpr fun w ↦ ?_
  have h := DFunLike.congr_fun
    (restrictToClosedAnnulus_comp_restrict (R := R) hrs w.inner_lt w.fst_le_snd w.snd.property.2)
  have hrs' : (r : ℝ) ≤ (s : ℝ) := hrs
  have heq : (fun f : OpenAnnulusRing R r ↦ restrictFamily (restrict hrs f) w) =
      restrictToClosedAnnulus (R := R) (hrs'.trans_lt w.inner_lt) w.fst_le_snd w.snd.property.2 :=
    funext fun f ↦ by simpa only [restrictFamily_apply, AlgHom.comp_apply] using h f
  rw [heq]
  exact uniformContinuous_restrictToClosedAnnulus _ _ _

instance : IsUniformAddGroup (OpenAnnulusRing R r) :=
  isUniformInducing_restrictFamily.isUniformAddGroup
    (restrictFamily (R := R) (r := r)).toAddMonoidHom

instance : IsTopologicalRing (OpenAnnulusRing R r) :=
  Topology.IsInducing.isTopologicalRing (restrictFamily (R := R) (r := r))
    isUniformInducing_restrictFamily.isInducing

instance : ContinuousSMul R (OpenAnnulusRing R r) := by
  apply continuousSMul_of_algebraMap
  apply continuous_iff.mpr
  intro w
  simp only [restrictFamily_apply, AlgHom.commutes]
  exact (AddMonoidHomClass.isometry_of_norm
    (algebraMap R (ClosedAnnulusRing R w.fst w.snd)).toAddMonoidHom
    ClosedAnnulusRing.norm_algebraMap).continuous

/-- Convergence in the open annulus is convergence in each compact-window norm. -/
theorem tendsto_iff {X : Type*} {l : Filter X} {f : X → OpenAnnulusRing R r}
    {g : OpenAnnulusRing R r} :
    Tendsto f l (𝓝 g) ↔ ∀ w : AnnulusWindow r,
      Tendsto (fun x ↦ restrictFamily (f x) w) l (𝓝 (restrictFamily g w)) :=
  isUniformInducing_restrictFamily.isInducing.tendsto_nhds_iff.trans tendsto_pi_nhds

/-- A family of series tends to zero as soon as, at every radius of the open annulus, its weighted
coefficients are bounded by a function tending to zero. -/
theorem tendsto_zero_of_forall_norm_mul_zpow_le {X : Type*} {l : Filter X}
    {f : X → OpenAnnulusRing R r}
    (h : ∀ ρ, 0 < ρ → (r : ℝ) < ρ → ρ < 1 → ∃ c : X → ℝ, Tendsto c l (𝓝 0) ∧
      ∀ᶠ x in l, ∀ n, ‖(f x : ℤ → R) n‖ * ρ ^ n ≤ c x) : Tendsto f l (𝓝 0) := by
  refine tendsto_iff.2 fun w ↦ ?_
  obtain ⟨c, hc, hfc⟩ := h w.fst Fact.out w.inner_lt w.fst.property.2
  obtain ⟨d, hd, hfd⟩ := h w.snd Fact.out (w.inner_lt.trans_le w.fst_le_snd) w.snd.property.2
  rw [map_zero, Pi.zero_apply]
  refine squeeze_zero_norm' ?_ (by simpa using hc.max hd)
  filter_upwards [hfc, hfd] with x hx hx'
  rw [restrictFamily_apply, ClosedAnnulusRing.norm_def, coe_restrictToClosedAnnulus]
  exact max_le_max (laurentGaussNorm_le hx) (laurentGaussNorm_le hx')

/-- A family containing a larger window for every compact window induces the same uniformity. -/
theorem isUniformInducing_restrictFamily_of_cofinal {ι : Type*} {σ : ι → AnnulusWindow r}
    (hσ : ∀ w : AnnulusWindow r, ∃ i, w ≤ σ i) :
    IsUniformInducing (fun (f : OpenAnnulusRing R r) i ↦ restrictFamily f (σ i)) := by
  choose i hi using hσ
  let transition (w : AnnulusWindow r) :=
    ClosedAnnulusRing.restrict (R := R) (NonemptyInterval.le_def.mp (hi w)).1 w.fst_le_snd
      (NonemptyInterval.le_def.mp (hi w)).2
  let extend (g : ∀ k, ClosedAnnulusRing R (σ k).fst (σ k).snd) (w : AnnulusWindow r) :=
    transition w (g (i w))
  have hextend : UniformContinuous extend :=
    (Pi.uniformContinuous_postcomp' _ (g := fun w ↦ transition w) fun w ↦
      uniformContinuous_addMonoidHom_of_continuous (f := transition w)
        (ClosedAnnulusRing.continuous_restrict _ _ _)).comp (Pi.uniformContinuous_precomp' _ i)
  have hcomp : extend ∘ (fun (f : OpenAnnulusRing R r) k ↦ restrictFamily f (σ k)) =
      restrictFamily := by
    funext f w
    simp only [Function.comp_apply, extend, transition, restrictFamily_apply]
    exact DFunLike.congr_fun
      (ClosedAnnulusRing.restrict_comp_restrictToClosedAnnulus (σ (i w)).inner_lt
        (σ (i w)).fst_le_snd (σ (i w)).snd.property.2 (NonemptyInterval.le_def.mp (hi w)).1
        w.fst_le_snd (NonemptyInterval.le_def.mp (hi w)).2) f
  refine IsUniformInducing.of_comp
    (f := fun (f : OpenAnnulusRing R r) k ↦ restrictFamily f (σ k))
    ((Pi.uniformContinuous_precomp' _ σ).comp isUniformInducing_restrictFamily.uniformContinuous)
    hextend ?_
  rw [hcomp]
  exact isUniformInducing_restrictFamily

/-- A pair of rational endpoints as a compact window in the open annulus. -/
def rationalAnnulusWindow
    (q : {q : ℚ × ℚ // max (r : ℝ) 0 < (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ q.2 ∧ (q.2 : ℝ) < 1}) :
    AnnulusWindow r :=
  ⟨⟨⟨q.val.1, q.property.1, q.property.2.1.trans_lt q.property.2.2⟩,
    ⟨q.val.2, q.property.1.trans_le q.property.2.1, q.property.2.2⟩⟩, q.property.2.1⟩

private theorem rationalAnnulusWindow_cofinal (w : AnnulusWindow r) :
    ∃ q, rationalAnnulusWindow (r := r) q ≥ w := by
  obtain ⟨a, ha, haw⟩ := exists_rat_btwn w.fst.property.1
  obtain ⟨b, hwb, hb⟩ := exists_rat_btwn w.snd.property.2
  have hw : (w.fst : ℝ) ≤ (w.snd : ℝ) := w.fst_le_snd
  exact ⟨⟨(a, b), ha, haw.le.trans (hw.trans hwb.le), hb⟩, haw.le, hwb.le⟩

/-- Compact windows with rational endpoints induce the uniformity of the open annulus. -/
theorem isUniformInducing_restrictFamily_rational :
    IsUniformInducing
      (fun (f : OpenAnnulusRing R r) q ↦ restrictFamily f (rationalAnnulusWindow q)) :=
  isUniformInducing_restrictFamily_of_cofinal rationalAnnulusWindow_cofinal

instance : (𝓤 (OpenAnnulusRing R r)).IsCountablyGenerated := by
  rw [← (isUniformInducing_restrictFamily_rational (R := R) (r := r)).comap_uniformity]
  exact Filter.comap.isCountablyGenerated _ _

instance : NonarchimedeanRing (OpenAnnulusRing R r) := by
  let (w : AnnulusWindow r) : NonarchimedeanRing (ClosedAnnulusRing R w.fst w.snd) :=
    IsUltrametricDist.nonarchimedeanRing
  have h : NonarchimedeanAddGroup (OpenAnnulusRing R r) :=
    TauCeti.nonarchimedeanAddGroup_induced (restrictFamily (R := R) (r := r))
  exact ⟨h.is_nonarchimedean⟩

/-- The finite Laurent truncations of an open-annulus series converge simultaneously on
all compact windows. -/
theorem hasSum_monomial (f : OpenAnnulusRing R r) :
    HasSum (fun n ↦ (monomial n ((f : ℤ → R) n) : OpenAnnulusRing R r)) f := by
  rw [← isUniformInducing_restrictFamily.isInducing.hasSum_iff, Pi.hasSum]
  intro w
  simpa only [Function.comp_apply, restrictFamily_apply, restrictToClosedAnnulus_monomial,
    coe_restrictToClosedAnnulus] using (restrictFamily f w).hasSum_monomial

/-- Finite Laurent coefficient families are dense on the open annulus. -/
theorem dense_finite_support :
    Dense {f : OpenAnnulusRing R r | (Function.support (f : ℤ → R)).Finite} := by
  intro f
  refine mem_closure_of_tendsto (hasSum_monomial f) (.of_forall fun S ↦ ?_)
  refine (Set.toFinite (S : Set ℤ)).subset fun n hn ↦ ?_
  contrapose! hn
  rw [Function.mem_support, not_ne_iff]
  have hn' : n ∉ S := hn
  simp [hn']

/-- Compact-window restriction embeds the open chart into the product of compact-window algebras. -/
theorem isUniformEmbedding_restrictFamily :
    IsUniformEmbedding (restrictFamily (R := R) (r := r)) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (AnnulusWindow r))
  refine ⟨isUniformInducing_restrictFamily, fun _ _ h ↦
    restrictToClosedAnnulus_injective w.inner_lt w.fst_le_snd w.snd.property.2 ?_⟩
  simpa only [restrictFamily_apply] using congrFun h w

instance : T2Space (OpenAnnulusRing R r) :=
  isUniformEmbedding_restrictFamily.isEmbedding.t2Space

private theorem mem_range_restrictFamily_iff_coeff
    {g : (w : AnnulusWindow r) → ClosedAnnulusRing R w.fst w.snd} :
    g ∈ Set.range (restrictFamily (R := R) (r := r)) ↔
      ∀ v w : AnnulusWindow r, ((g v : ℤ → R)) = (g w : ℤ → R) := by
  constructor
  · rintro ⟨f, rfl⟩ v w
    simp
  · intro hg
    obtain ⟨w₀⟩ := (inferInstance : Nonempty (AnnulusWindow r))
    let a : ℤ → R := g w₀
    have ha : a ∈ annularCoeff R r := by
      refine mem_annularCoeff.mpr fun ρ hρ hrρ hρ₁ ↦ ?_
      let w : AnnulusWindow r := NonemptyInterval.pure ⟨ρ, max_lt hrρ hρ, hρ₁⟩
      dsimp only [a]
      rw [hg w₀ w]
      exact (mem_closedAnnulusCoeff.mp (g w).coeff_mem).1
    refine ⟨ofCoeffs a ha, funext fun w ↦ ClosedAnnulusRing.ext fun n ↦ ?_⟩
    rw [restrictFamily_apply, coe_restrictToClosedAnnulus, coe_ofCoeffs]
    exact congrFun (hg w₀ w) n

/-- The image in the product consists exactly of families compatible with restriction. -/
theorem mem_range_restrictFamily
    {g : (w : AnnulusWindow r) → ClosedAnnulusRing R w.fst w.snd} :
    g ∈ Set.range (restrictFamily (R := R) (r := r)) ↔
      ∀ v w : AnnulusWindow r, ∀ h : w ≤ v,
        (g v).restrict (NonemptyInterval.le_def.mp h).1 w.fst_le_snd
          (NonemptyInterval.le_def.mp h).2 = g w := by
  rw [mem_range_restrictFamily_iff_coeff]
  refine ⟨fun h v w hvw ↦ ClosedAnnulusRing.ext fun n ↦ ?_, fun h v w ↦ ?_⟩
  · rw [ClosedAnnulusRing.coe_restrict]
    exact congrFun (h v w) n
  · have hcoeff (u t : AnnulusWindow r) (hut : u ≤ t) :
        (g t : ℤ → R) = (g u : ℤ → R) := by
      simpa only [ClosedAnnulusRing.coe_restrict] using
        congrArg (fun x : ClosedAnnulusRing R u.fst u.snd ↦ (x : ℤ → R)) (h t u hut)
    exact (hcoeff v (v ⊔ w) le_sup_left).symm.trans (hcoeff w (v ⊔ w) le_sup_right)

/-- The compact-window image is a closed subspace of the product. -/
theorem isClosed_range_restrictFamily :
    IsClosed (Set.range (restrictFamily (R := R) (r := r))) := by
  rw [show Set.range (restrictFamily (R := R) (r := r)) =
      {g | ∀ v w : AnnulusWindow r, (g v : ℤ → R) = (g w : ℤ → R)} from
    Set.ext fun _ ↦ mem_range_restrictFamily_iff_coeff]
  simp only [Set.ofPred_forall]
  have hc (w : AnnulusWindow r) :
      Continuous (fun g : (v : AnnulusWindow r) → ClosedAnnulusRing R v.fst v.snd ↦
        (g w : ℤ → R)) :=
    continuous_pi fun n ↦ (ClosedAnnulusRing.uniformContinuous_coeff n).continuous.comp
      (continuous_apply w)
  exact isClosed_iInter fun v ↦ isClosed_iInter fun w ↦ isClosed_eq (hc v) (hc w)

instance : CompleteSpace (OpenAnnulusRing R r) :=
  isUniformInducing_restrictFamily.completeSpace isClosed_range_restrictFamily.isComplete

/-- The Laurent-polynomial inclusion is obtained from the compatible compact-window inclusions. -/
noncomputable def ofLaurentPolynomial : LaurentPolynomial R →ₐ[R] OpenAnnulusRing R r :=
  (AlgEquiv.ofInjective _ isUniformEmbedding_restrictFamily.injective).symm.toAlgHom.comp
    ((AlgHom.pi fun w : AnnulusWindow r ↦
      ClosedAnnulusRing.ofLaurentPolynomial (R := R) (r := w.fst) (s := w.snd)).codRestrict
      restrictFamily.range fun p ↦ by
        apply (AlgHom.mem_range restrictFamily).mpr
        exact mem_range_restrictFamily_iff_coeff.mpr fun v w ↦ by
          simp only [AlgHom.pi_apply, ClosedAnnulusRing.coe_ofLaurentPolynomial])

/-- On each compact window, the Laurent-polynomial inclusion is the closed-annulus inclusion. -/
theorem restrictFamily_ofLaurentPolynomial (p : LaurentPolynomial R) (w : AnnulusWindow r) :
    restrictFamily (ofLaurentPolynomial p) w = ClosedAnnulusRing.ofLaurentPolynomial p := by
  simp only [ofLaurentPolynomial, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    ← AlgEquiv.ofInjective_apply restrictFamily isUniformEmbedding_restrictFamily.injective,
    AlgEquiv.apply_symm_apply, AlgHom.coe_codRestrict, AlgHom.pi_apply]

/-- The Laurent-polynomial inclusion preserves the coefficient family. -/
@[simp]
theorem coe_ofLaurentPolynomial (p : LaurentPolynomial R) :
    (ofLaurentPolynomial (r := r) p : ℤ → R) = p.coeff := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (AnnulusWindow r))
  simpa only [restrictFamily_apply, coe_restrictToClosedAnnulus,
    ClosedAnnulusRing.coe_ofLaurentPolynomial] using
    congrArg (fun f : ClosedAnnulusRing R w.fst w.snd ↦ (f : ℤ → R))
      (restrictFamily_ofLaurentPolynomial p w)

/-- The compact restriction of a Laurent polynomial is its closed-annulus inclusion. -/
@[simp]
theorem restrictToClosedAnnulus_ofLaurentPolynomial {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    (hrα : (r : ℝ) < α) (hαβ : α ≤ β) (hβ₁ : β < 1) (p : LaurentPolynomial R) :
    restrictToClosedAnnulus hrα hαβ hβ₁ (ofLaurentPolynomial p) =
      ClosedAnnulusRing.ofLaurentPolynomial p := by
  ext n
  simp

/-- The Laurent-polynomial inclusion sends `T n` to the degree-`n` monomial. -/
@[simp]
theorem ofLaurentPolynomial_T (n : ℤ) :
    ofLaurentPolynomial (R := R) (r := r) (LaurentPolynomial.T n) = monomial n 1 := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (AnnulusWindow r))
  apply restrictToClosedAnnulus_injective w.inner_lt w.fst_le_snd w.snd.property.2
  simp only [restrictToClosedAnnulus_ofLaurentPolynomial, ClosedAnnulusRing.ofLaurentPolynomial_T,
    restrictToClosedAnnulus_monomial]

/-- The inclusion of Laurent polynomials into the open annulus is injective. -/
theorem ofLaurentPolynomial_injective :
    Function.Injective (ofLaurentPolynomial (R := R) (r := r)) := by
  intro p q hpq
  obtain ⟨w⟩ := (inferInstance : Nonempty (AnnulusWindow r))
  apply ClosedAnnulusRing.ofLaurentPolynomial_injective (r := w.fst) (s := w.snd)
  simpa only [restrictToClosedAnnulus_ofLaurentPolynomial] using
    congrArg (restrictToClosedAnnulus w.inner_lt w.fst_le_snd w.snd.property.2) hpq

/-- An open-annulus series comes from a Laurent polynomial exactly when its support is finite. -/
theorem mem_range_ofLaurentPolynomial_iff {f : OpenAnnulusRing R r} :
    f ∈ (ofLaurentPolynomial (R := R) (r := r)).range ↔
      (Function.support (f : ℤ → R)).Finite := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (AnnulusWindow r))
  rw [← coe_restrictToClosedAnnulus w.inner_lt w.fst_le_snd w.snd.property.2 f,
    ← ClosedAnnulusRing.mem_range_ofLaurentPolynomial_iff]
  simp only [AlgHom.mem_range,
    ← restrictToClosedAnnulus_ofLaurentPolynomial w.inner_lt w.fst_le_snd w.snd.property.2,
    (restrictToClosedAnnulus_injective (R := R) w.inner_lt w.fst_le_snd w.snd.property.2).eq_iff]

/-- Laurent polynomials have dense image in the compact-window topology. -/
theorem denseRange_ofLaurentPolynomial :
    DenseRange (ofLaurentPolynomial (R := R) (r := r)) :=
  dense_finite_support.mono fun f hf ↦ (mem_range_ofLaurentPolynomial_iff (f := f)).2 hf

/-- Open-chart restriction commutes with the Laurent-polynomial inclusion. -/
@[simp]
theorem restrict_ofLaurentPolynomial {s : Set.Iio (1 : ℝ)} (hrs : r ≤ s)
    (p : LaurentPolynomial R) :
    restrict hrs (ofLaurentPolynomial p) = ofLaurentPolynomial p := by
  ext n
  simp

/-- Each Laurent coefficient is uniformly continuous in the compact-window uniformity. -/
theorem uniformContinuous_coeff (n : ℤ) :
    UniformContinuous (fun f : OpenAnnulusRing R r ↦ (f : ℤ → R) n) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (AnnulusWindow r))
  have hc := (ClosedAnnulusRing.uniformContinuous_coeff (R := R) (r := w.fst)
    (s := w.snd) n).comp (uniformContinuous_restrictToClosedAnnulus (R := R)
      w.inner_lt w.fst_le_snd w.snd.property.2)
  have heq : (fun g : ClosedAnnulusRing R w.fst w.snd ↦ (g : ℤ → R) n) ∘
      restrictToClosedAnnulus w.inner_lt w.fst_le_snd w.snd.property.2 =
      (fun f : OpenAnnulusRing R r ↦ (f : ℤ → R) n) :=
    funext fun f ↦ congrFun (coe_restrictToClosedAnnulus w.inner_lt w.fst_le_snd
      w.snd.property.2 f) n
  exact heq ▸ hc

section Seminorms

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- The compact-window Gauss seminorm is the larger of the two endpoint Gauss norms. -/
noncomputable def windowSeminorm (w : AnnulusWindow r) : Seminorm K (OpenAnnulusRing K r) :=
  (normSeminorm K (ClosedAnnulusRing K w.fst w.snd)).comp
    ((restrictToClosedAnnulus w.inner_lt w.fst_le_snd w.snd.property.2).toLinearMap)

/-- The window seminorm is the norm of the restricted series. -/
theorem windowSeminorm_eq_norm (w : AnnulusWindow r) (f : OpenAnnulusRing K r) :
    windowSeminorm w f = ‖restrictToClosedAnnulus w.inner_lt w.fst_le_snd w.snd.property.2 f‖ := by
  rw [windowSeminorm, Seminorm.comp_apply, coe_normSeminorm, AlgHom.toLinearMap_apply]

/-- The window seminorm is the maximum of the two endpoint Gauss norms. -/
theorem windowSeminorm_apply (w : AnnulusWindow r) (f : OpenAnnulusRing K r) :
    windowSeminorm w f =
      max (laurentGaussNorm w.fst (f : ℤ → K))
        (laurentGaussNorm w.snd (f : ℤ → K)) := by
  rw [windowSeminorm_eq_norm, ClosedAnnulusRing.norm_def, coe_restrictToClosedAnnulus]

/-- The window seminorm of a Laurent monomial uses the larger of its two endpoint weights. -/
@[simp]
theorem windowSeminorm_monomial (w : AnnulusWindow r) (n : ℤ) (c : K) :
    windowSeminorm w (monomial n c) =
      max (‖c‖ * (w.fst : ℝ) ^ n) (‖c‖ * (w.snd : ℝ) ^ n) := by
  rw [windowSeminorm_eq_norm, restrictToClosedAnnulus_monomial, ClosedAnnulusRing.norm_monomial]

/-- A constant series has window seminorm equal to the norm of its coefficient. -/
@[simp]
theorem windowSeminorm_algebraMap (w : AnnulusWindow r) (c : K) :
    windowSeminorm w (algebraMap K (OpenAnnulusRing K r) c) = ‖c‖ := by
  rw [windowSeminorm_eq_norm, AlgHom.commutes, ClosedAnnulusRing.norm_algebraMap]

/-- Compact-window Gauss seminorms are submultiplicative. -/
theorem windowSeminorm_mul_le (w : AnnulusWindow r) (f g : OpenAnnulusRing K r) :
    windowSeminorm w (f * g) ≤ windowSeminorm w f * windowSeminorm w g := by
  simpa only [windowSeminorm_eq_norm, restrictFamily_apply, map_mul] using
    norm_mul_le (restrictFamily f w) (restrictFamily g w)

/-- Compact-window Gauss seminorms satisfy the ultrametric inequality. -/
theorem isNonarchimedean_windowSeminorm (w : AnnulusWindow r) :
    IsNonarchimedean (windowSeminorm (K := K) w) := by
  intro f g
  let φ : OpenAnnulusRing K r →ₐ[K] ClosedAnnulusRing K w.fst w.snd :=
    restrictToClosedAnnulus w.inner_lt w.fst_le_snd w.snd.property.2
  simp only [windowSeminorm_eq_norm]
  calc
    ‖φ (f + g)‖ = ‖φ f + φ g‖ := congrArg (‖·‖) (φ.toAddMonoidHom.map_add f g)
    _ ≤ max ‖φ f‖ ‖φ g‖ := IsUltrametricDist.isNonarchimedean_norm (φ f) (φ g)

/-- The endpoint-maximum Gauss seminorms generate the open chart's topology. -/
theorem withSeminorms_windowSeminorm :
    WithSeminorms (windowSeminorm (K := K) (r := r)) := by
  have hp := isUniformInducing_restrictFamily.isInducing.withSeminorms
    (f := (restrictFamily (R := K) (r := r)).toLinearMap)
    (withSeminorms_pi fun w : AnnulusWindow r ↦
      norm_withSeminorms K (ClosedAnnulusRing K w.fst w.snd))
  convert hp.congr_equiv (Equiv.sigmaUnique (AnnulusWindow r) (fun _ ↦ Unit)).symm using 1
  funext w
  ext f
  simp only [Function.comp_apply, Equiv.sigmaUnique_symm_apply, SeminormFamily.comp_apply,
    SeminormFamily.sigma, Seminorm.comp_apply, LinearMap.proj_apply, AlgHom.toLinearMap_apply,
    restrictFamily_apply, windowSeminorm_eq_norm, coe_normSeminorm]

end Seminorms

end OpenAnnulusRing

end TauCeti
