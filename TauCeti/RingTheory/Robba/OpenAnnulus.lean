/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Robba.ClosedAnnulus
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Topology.Algebra.Nonarchimedean.Lattice
import TauCeti.Topology.Algebra.Nonarchimedean.Pi

/-!
# Fréchet topology of an open annulus

A series on an open annulus is determined by its compatible restrictions to compact windows.
`OpenAnnulusRing` carries the uniformity induced by these restrictions. Its algebra is transported
from `RobbaRing.annulus` by `OpenAnnulusRing.toAnnulusAlgEquiv`, so the Gauss topology and the
coefficient subtypes' pointwise topology can be used together.
The compact-window Gauss seminorms generate its topology. Compatibility is a closed condition,
so the chart is complete. Rational endpoints suffice to induce the uniformity. The cofinality proof
follows the closed-disc argument in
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

/-- A nonempty compact radius interval inside the open annulus `max 0 r < |t| < 1`. -/
structure AnnulusWindow (r : ℝ) where
  /-- Inner radius. -/
  lower : ℝ
  /-- Outer radius. -/
  upper : ℝ
  lower_pos : 0 < lower
  inner_lt : r < lower
  lower_le_upper : lower ≤ upper
  upper_lt_one : upper < 1

namespace AnnulusWindow

variable {r : ℝ}

/-- When `r < 1`, a positive radius strictly between `r` and `1` gives a compact window. -/
instance [Fact (r < 1)] : Nonempty (AnnulusWindow r) := by
  obtain ⟨ρ, hρ, hρ₁⟩ := exists_between (max_lt Fact.out zero_lt_one : max r 0 < 1)
  exact ⟨⟨ρ, ρ, (le_max_right r 0).trans_lt hρ, (le_max_left r 0).trans_lt hρ, le_rfl, hρ₁⟩⟩

instance (w : AnnulusWindow r) : Fact (0 < w.lower) := ⟨w.lower_pos⟩

instance (w : AnnulusWindow r) : Fact (0 < w.upper) := ⟨w.lower_pos.trans_le w.lower_le_upper⟩

/-- Two compact windows lie in their common hull. -/
def hull (v w : AnnulusWindow r) : AnnulusWindow r where
  lower := min v.lower w.lower
  upper := max v.upper w.upper
  lower_pos := lt_min v.lower_pos w.lower_pos
  inner_lt := lt_min v.inner_lt w.inner_lt
  lower_le_upper := (min_le_left _ _).trans (v.lower_le_upper.trans (le_max_left _ _))
  upper_lt_one := max_lt v.upper_lt_one w.upper_lt_one

@[simp]
theorem lower_hull (v w : AnnulusWindow r) : (v.hull w).lower = min v.lower w.lower := (rfl)

@[simp]
theorem upper_hull (v w : AnnulusWindow r) : (v.hull w).upper = max v.upper w.upper := (rfl)

end AnnulusWindow

/-- The open Robba annular algebra with its compact-window Gauss topology.
The sole datum is a series from the corresponding Robba annular subalgebra. -/
structure OpenAnnulusRing (R : Type*) [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
    (r : ℝ) where
  /-- The underlying series on the open annulus. -/
  toAnnulus : annulus R r

namespace OpenAnnulusRing

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] {r : ℝ}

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

-- Keep the bundled equivalence head available to the generic map and inverse simp laws.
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
  funext n
  simpa only [coeffAddHom_apply, Finset.sum_apply] using map_sum (coeffAddHom n) f S

/-- Restriction to a smaller open annulus preserves the Laurent series. -/
noncomputable def restrict {s : ℝ} (hrs : r ≤ s) :
    OpenAnnulusRing R r →ₐ[R] OpenAnnulusRing R s :=
  toAnnulusAlgEquiv.symm.toAlgHom.comp
    ((Subalgebra.inclusion (annulus_mono hrs)).comp toAnnulusAlgEquiv.toAlgHom)

/-- Open-chart restriction agrees with inclusion of the underlying Robba annular subalgebras. -/
theorem toAnnulus_restrict {s : ℝ} (hrs : r ≤ s) (f : OpenAnnulusRing R r) :
    (restrict hrs f).toAnnulus = Subalgebra.inclusion (annulus_mono hrs) f.toAnnulus := (rfl)

@[simp]
theorem coe_restrict {s : ℝ} (hrs : r ≤ s) (f : OpenAnnulusRing R r) :
    (restrict hrs f : ℤ → R) = (f : ℤ → R) := (rfl)

/-- Restriction to a smaller open annulus is injective. -/
theorem restrict_injective {s : ℝ} (hrs : r ≤ s) :
    Function.Injective (restrict (R := R) hrs) :=
  toAnnulusAlgEquiv.symm.injective.comp
    ((Subalgebra.inclusion_injective (annulus_mono hrs)).comp toAnnulusAlgEquiv.injective)

@[simp]
theorem restrict_refl :
    restrict (R := R) (le_refl r) = AlgHom.id R (OpenAnnulusRing R r) :=
  AlgHom.ext fun f ↦ ext fun n ↦ congrFun (coe_restrict (le_refl r) f) n

@[simp]
theorem restrict_comp_restrict {s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t) :
    (restrict (R := R) hst).comp (restrict hrs) = restrict (hrs.trans hst) := by
  refine AlgHom.ext fun f ↦ ext fun n ↦ ?_
  simp only [AlgHom.comp_apply, coe_restrict]

/-- Restriction of an open-annulus series to a compact window. -/
noncomputable def restrictToClosedAnnulus {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    (hrα : r < α) (hαβ : α ≤ β) (hβ₁ : β < 1) :
    OpenAnnulusRing R r →ₐ[R] ClosedAnnulusRing R α β :=
  (annulusToClosedAnnulus hrα hαβ hβ₁).comp toAnnulusAlgEquiv.toAlgHom

@[simp]
theorem coe_restrictToClosedAnnulus {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    (hrα : r < α) (hαβ : α ≤ β) (hβ₁ : β < 1) (f : OpenAnnulusRing R r) :
    (restrictToClosedAnnulus hrα hαβ hβ₁ f : ℤ → R) = (f : ℤ → R) :=
  coe_annulusToClosedAnnulus hrα hαβ hβ₁ f.toAnnulus

@[simp]
theorem restrictToClosedAnnulus_monomial {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    (hrα : r < α) (hαβ : α ≤ β) (hβ₁ : β < 1) (n : ℤ) (c : R) :
    restrictToClosedAnnulus hrα hαβ hβ₁ (monomial n c) = ClosedAnnulusRing.monomial n c :=
  annulusToClosedAnnulus_monomial hrα hαβ hβ₁ n c

/-- Compact-window restriction is injective because it preserves every Laurent coefficient. -/
theorem restrictToClosedAnnulus_injective {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    (hrα : r < α) (hαβ : α ≤ β) (hβ₁ : β < 1) :
    Function.Injective (restrictToClosedAnnulus (R := R) hrα hαβ hβ₁) :=
  (annulusToClosedAnnulus_injective hrα hαβ hβ₁).comp toAnnulusAlgEquiv.injective

/-- Restricting through a smaller open chart gives the same compact-window restriction. -/
@[simp]
theorem restrictToClosedAnnulus_comp_restrict {s α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    (hrs : r ≤ s) (hsα : s < α) (hαβ : α ≤ β) (hβ₁ : β < 1) :
    (restrictToClosedAnnulus (R := R) hsα hαβ hβ₁).comp (restrict hrs) =
      restrictToClosedAnnulus (hrs.trans_lt hsα) hαβ hβ₁ := by
  refine AlgHom.ext fun f ↦ ?_
  exact DFunLike.congr_fun (annulusToClosedAnnulus_comp_inclusion hrs hsα hαβ hβ₁) f.toAnnulus

/-- Restricting through a larger compact window gives the same compact-window restriction. -/
@[simp]
theorem _root_.TauCeti.ClosedAnnulusRing.restrict_comp_restrictToClosedAnnulus {α β α' β' : ℝ}
    [Fact (0 < α)] [Fact (0 < β)] [Fact (0 < α')] [Fact (0 < β')]
    (hrα : r < α) (hαβ : α ≤ β) (hβ₁ : β < 1) (hαα' : α ≤ α')
    (hα'β' : α' ≤ β') (hβ'β : β' ≤ β) :
    (ClosedAnnulusRing.restrict (R := R) hαα' hα'β' hβ'β).comp
      (restrictToClosedAnnulus hrα hαβ hβ₁) =
        restrictToClosedAnnulus (hrα.trans_le hαα') hα'β' (hβ'β.trans_lt hβ₁) := by
  refine AlgHom.ext fun f ↦ ?_
  exact DFunLike.congr_fun
    (restrict_comp_annulusToClosedAnnulus hrα hαβ hβ₁ hαα' hα'β' hβ'β) f.toAnnulus

/-- The algebra homomorphism collecting all compact-window restrictions of an open chart. -/
noncomputable def restrictFamily :
    OpenAnnulusRing R r →ₐ[R] (w : AnnulusWindow r) → ClosedAnnulusRing R w.lower w.upper :=
  AlgHom.pi fun w ↦ restrictToClosedAnnulus w.inner_lt w.lower_le_upper w.upper_lt_one

@[simp]
theorem restrictFamily_apply (f : OpenAnnulusRing R r) (w : AnnulusWindow r) :
    restrictFamily f w = restrictToClosedAnnulus w.inner_lt w.lower_le_upper w.upper_lt_one f :=
  (rfl)

/-- The chart's uniformity is induced by the compact-window Gauss norms. When `1 ≤ r`
there are no windows and this gives the indiscrete uniformity. -/
noncomputable instance instUniformSpaceAnnulus : UniformSpace (OpenAnnulusRing R r) :=
  UniformSpace.comap restrictFamily inferInstance

/-- The compact-window restrictions induce the uniformity of the chart. -/
theorem isUniformInducing_restrictFamily :
    IsUniformInducing (restrictFamily (R := R) (r := r)) :=
  isUniformInducing_iff_uniformSpace.mpr (rfl)

/-- Restriction from an open annulus to a compact window is uniformly continuous. -/
theorem uniformContinuous_restrictToClosedAnnulus {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    (hrα : r < α) (hαβ : α ≤ β) (hβ₁ : β < 1) :
    UniformContinuous (restrictToClosedAnnulus (R := R) hrα hαβ hβ₁) :=
  (uniformContinuous_pi.mp isUniformInducing_restrictFamily.uniformContinuous)
    ⟨α, β, Fact.out, hrα, hαβ, hβ₁⟩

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
theorem uniformContinuous_restrict {s : ℝ} (hrs : r ≤ s) :
    UniformContinuous (restrict (R := R) hrs) := by
  refine uniformContinuous_iff.mpr fun w ↦ ?_
  have h := DFunLike.congr_fun
    (restrictToClosedAnnulus_comp_restrict (R := R) hrs w.inner_lt w.lower_le_upper w.upper_lt_one)
  have heq : (fun f : OpenAnnulusRing R r ↦ restrictFamily (restrict hrs f) w) =
      restrictToClosedAnnulus (R := R) (hrs.trans_lt w.inner_lt) w.lower_le_upper w.upper_lt_one :=
    funext h
  rw [heq]
  exact uniformContinuous_restrictToClosedAnnulus _ _ _

instance : IsUniformAddGroup (OpenAnnulusRing R r) :=
  isUniformInducing_restrictFamily.isUniformAddGroup
    (restrictFamily (R := R) (r := r)).toAddMonoidHom

instance : IsTopologicalRing (OpenAnnulusRing R r) := by
  have := (inferInstance : IsUniformAddGroup (OpenAnnulusRing R r)).isTopologicalAddGroup
  exact { continuous_mul := (isUniformInducing_restrictFamily.isInducing.continuousMul
    (restrictFamily (R := R) (r := r))).continuous_mul }

instance : ContinuousSMul R (OpenAnnulusRing R r) := by
  apply continuousSMul_of_algebraMap
  apply continuous_iff.mpr
  intro w
  simp only [restrictFamily_apply, AlgHom.commutes]
  exact (AddMonoidHomClass.isometry_of_norm
    (algebraMap R (ClosedAnnulusRing R w.lower w.upper)).toAddMonoidHom
    ClosedAnnulusRing.norm_algebraMap).continuous

/-- Convergence in the open annulus is convergence in each compact-window norm. -/
theorem tendsto_iff {X : Type*} {l : Filter X} {f : X → OpenAnnulusRing R r}
    {g : OpenAnnulusRing R r} :
    Tendsto f l (𝓝 g) ↔ ∀ w : AnnulusWindow r,
      Tendsto (fun x ↦ restrictFamily (f x) w) l (𝓝 (restrictFamily g w)) :=
  isUniformInducing_restrictFamily.isInducing.tendsto_nhds_iff.trans tendsto_pi_nhds

/-- A family containing a larger window for every compact window induces the same uniformity. -/
theorem isUniformInducing_restrictFamily_of_cofinal {ι : Type*} {σ : ι → AnnulusWindow r}
    (hσ : ∀ w : AnnulusWindow r, ∃ i, (σ i).lower ≤ w.lower ∧ w.upper ≤ (σ i).upper) :
    IsUniformInducing (fun (f : OpenAnnulusRing R r) i ↦ restrictFamily f (σ i)) := by
  choose i hi using hσ
  let extend (g : ∀ k, ClosedAnnulusRing R (σ k).lower (σ k).upper) (w : AnnulusWindow r) :=
    (g (i w)).restrict (hi w).1 w.lower_le_upper (hi w).2
  have hextend : UniformContinuous extend := uniformContinuous_pi.mpr fun w ↦
    (uniformContinuous_addMonoidHom_of_continuous
      (f := ClosedAnnulusRing.restrict (R := R) (hi w).1 w.lower_le_upper (hi w).2)
      (ClosedAnnulusRing.continuous_restrict _ _ _)).comp (Pi.uniformContinuous_proj _ (i w))
  have hcomp : extend ∘ (fun (f : OpenAnnulusRing R r) k ↦ restrictFamily f (σ k)) =
      restrictFamily := by
    funext f w
    exact DFunLike.congr_fun
      (ClosedAnnulusRing.restrict_comp_restrictToClosedAnnulus (σ (i w)).inner_lt
        (σ (i w)).lower_le_upper (σ (i w)).upper_lt_one (hi w).1 w.lower_le_upper (hi w).2) f
  refine IsUniformInducing.of_comp
    (f := fun (f : OpenAnnulusRing R r) k ↦ restrictFamily f (σ k))
    ((Pi.uniformContinuous_precomp' _ σ).comp isUniformInducing_restrictFamily.uniformContinuous)
    hextend ?_
  rw [hcomp]
  exact isUniformInducing_restrictFamily

private def rationalAnnulusWindow
    (q : {q : ℚ × ℚ // max r 0 < (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ q.2 ∧ (q.2 : ℝ) < 1}) :
    AnnulusWindow r :=
  ⟨q.val.1, q.val.2, (le_max_right r 0).trans_lt q.property.1,
    (le_max_left r 0).trans_lt q.property.1, q.property.2.1, q.property.2.2⟩

private theorem rationalAnnulusWindow_cofinal (w : AnnulusWindow r) :
    ∃ q, (rationalAnnulusWindow (r := r) q).lower ≤ w.lower ∧
      w.upper ≤ (rationalAnnulusWindow q).upper := by
  obtain ⟨a, ha, haw⟩ := exists_rat_btwn (max_lt w.inner_lt w.lower_pos)
  obtain ⟨b, hwb, hb⟩ := exists_rat_btwn w.upper_lt_one
  exact ⟨⟨(a, b), ha, haw.le.trans (w.lower_le_upper.trans hwb.le), hb⟩, haw.le, hwb.le⟩

/-- Rational compact windows suffice to generate the uniformity of an open annulus. -/
instance : (𝓤 (OpenAnnulusRing R r)).IsCountablyGenerated := by
  rw [← (isUniformInducing_restrictFamily_of_cofinal (R := R)
    (σ := rationalAnnulusWindow) rationalAnnulusWindow_cofinal).comap_uniformity]
  exact Filter.comap.isCountablyGenerated _ _

instance : NonarchimedeanRing (OpenAnnulusRing R r) := by
  let (w : AnnulusWindow r) : NonarchimedeanRing (ClosedAnnulusRing R w.lower w.upper) :=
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
theorem isUniformEmbedding_restrictFamily [Fact (r < 1)] :
    IsUniformEmbedding (restrictFamily (R := R) (r := r)) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (AnnulusWindow r))
  exact ⟨isUniformInducing_restrictFamily, fun _ _ h ↦
    restrictToClosedAnnulus_injective w.inner_lt w.lower_le_upper w.upper_lt_one (congrFun h w)⟩

instance [Fact (r < 1)] : T2Space (OpenAnnulusRing R r) :=
  isUniformEmbedding_restrictFamily.isEmbedding.t2Space

private theorem mem_range_restrictFamily_iff_coeff
    {g : (w : AnnulusWindow r) → ClosedAnnulusRing R w.lower w.upper} :
    g ∈ Set.range (restrictFamily (R := R) (r := r)) ↔
      ∀ v w : AnnulusWindow r, ((g v : ℤ → R)) = (g w : ℤ → R) := by
  constructor
  · rintro ⟨f, rfl⟩ v w
    simp
  · intro hg
    rcases lt_or_ge r 1 with hr | hr
    · have : Fact (r < 1) := ⟨hr⟩
      obtain ⟨w₀⟩ := (inferInstance : Nonempty (AnnulusWindow r))
      let a : ℤ → R := g w₀
      have ha : a ∈ annularCoeff R r := by
        refine mem_annularCoeff.mpr fun ρ hρ hrρ hρ₁ ↦ ?_
        let w : AnnulusWindow r := ⟨ρ, ρ, hρ, hrρ, le_rfl, hρ₁⟩
        simpa only [a, hg w₀ w] using (mem_closedAnnulusCoeff.mp (g w).coeff_mem).1
      let f : RobbaRing R := ⟨a, annularCoeff_le_robbaCoeff hr ha⟩
      refine ⟨⟨⟨f, mem_annulus.mpr ha⟩⟩, funext fun w ↦ ClosedAnnulusRing.ext fun n ↦ ?_⟩
      rw [restrictFamily_apply, coe_restrictToClosedAnnulus]
      exact congrFun (hg w₀ w) n
    · refine ⟨0, funext fun w ↦ ?_⟩
      exact False.elim ((w.inner_lt.trans_le w.lower_le_upper).trans w.upper_lt_one |>.not_ge hr)

/-- The image in the product consists exactly of families compatible with restriction. -/
theorem mem_range_restrictFamily
    {g : (w : AnnulusWindow r) → ClosedAnnulusRing R w.lower w.upper} :
    g ∈ Set.range (restrictFamily (R := R) (r := r)) ↔
      ∀ v w : AnnulusWindow r, ∀ (hl : v.lower ≤ w.lower) (hu : w.upper ≤ v.upper),
        (g v).restrict hl w.lower_le_upper hu = g w := by
  rw [mem_range_restrictFamily_iff_coeff]
  refine ⟨fun h v w hl hu ↦ ClosedAnnulusRing.ext fun n ↦ ?_, fun h v w ↦ ?_⟩
  · rw [ClosedAnnulusRing.coe_restrict]
    exact congrFun (h v w) n
  · have hcoeff (u : AnnulusWindow r) (hl : (v.hull w).lower ≤ u.lower)
        (hu : u.upper ≤ (v.hull w).upper) :
        (g (v.hull w) : ℤ → R) = (g u : ℤ → R) :=
      (ClosedAnnulusRing.coe_restrict hl u.lower_le_upper hu (g (v.hull w))).symm.trans
        (congrArg (fun x : ClosedAnnulusRing R u.lower u.upper ↦ (x : ℤ → R))
          (h (v.hull w) u hl hu))
    exact (hcoeff v (min_le_left _ _) (le_max_left _ _)).symm.trans
      (hcoeff w (min_le_right _ _) (le_max_right _ _))

/-- The compact-window image is a closed subspace of the product. -/
theorem isClosed_range_restrictFamily :
    IsClosed (Set.range (restrictFamily (R := R) (r := r))) := by
  have hr : Set.range (restrictFamily (R := R) (r := r)) =
      {g | ∀ (v w : AnnulusWindow r) (n : ℤ), (g v : ℤ → R) n = (g w : ℤ → R) n} := by
    ext g
    exact mem_range_restrictFamily_iff_coeff.trans ⟨fun h v w n ↦ congrFun (h v w) n,
      fun h v w ↦ funext (h v w)⟩
  rw [hr]
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun v ↦ isClosed_iInter fun w ↦ isClosed_iInter fun n ↦ ?_
  exact isClosed_eq ((ClosedAnnulusRing.uniformContinuous_coeff n).continuous.comp
    (continuous_apply v)) ((ClosedAnnulusRing.uniformContinuous_coeff n).continuous.comp
    (continuous_apply w))

instance : CompleteSpace (OpenAnnulusRing R r) :=
  isUniformInducing_restrictFamily.completeSpace isClosed_range_restrictFamily.isComplete

/-- The projective-limit realization is a closed embedding. -/
theorem isClosedEmbedding_restrictFamily [Fact (r < 1)] :
    IsClosedEmbedding (restrictFamily (R := R) (r := r)) :=
  ⟨isUniformEmbedding_restrictFamily.isEmbedding, isClosed_range_restrictFamily⟩

/-- Each Laurent coefficient is uniformly continuous in the compact-window uniformity. -/
theorem uniformContinuous_coeff [Fact (r < 1)] (n : ℤ) :
    UniformContinuous (fun f : OpenAnnulusRing R r ↦ (f : ℤ → R) n) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (AnnulusWindow r))
  have hc := (ClosedAnnulusRing.uniformContinuous_coeff (R := R) (r := w.lower)
    (s := w.upper) n).comp (uniformContinuous_restrictToClosedAnnulus (R := R)
      w.inner_lt w.lower_le_upper w.upper_lt_one)
  have heq : (fun g : ClosedAnnulusRing R w.lower w.upper ↦ (g : ℤ → R) n) ∘
      restrictToClosedAnnulus w.inner_lt w.lower_le_upper w.upper_lt_one =
      (fun f : OpenAnnulusRing R r ↦ (f : ℤ → R) n) :=
    funext fun f ↦ congrFun (coe_restrictToClosedAnnulus w.inner_lt w.lower_le_upper
      w.upper_lt_one f) n
  exact heq ▸ hc

section Seminorms

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- The compact-window Gauss seminorm is the larger of the two endpoint Gauss norms. -/
noncomputable def windowSeminorm (w : AnnulusWindow r) : Seminorm K (OpenAnnulusRing K r) :=
  (normSeminorm K (ClosedAnnulusRing K w.lower w.upper)).comp
    ((restrictToClosedAnnulus w.inner_lt w.lower_le_upper w.upper_lt_one).toLinearMap)

/-- The window seminorm is the norm of the restricted series. -/
theorem windowSeminorm_eq_norm (w : AnnulusWindow r) (f : OpenAnnulusRing K r) :
    windowSeminorm w f = ‖restrictToClosedAnnulus w.inner_lt w.lower_le_upper w.upper_lt_one f‖ :=
  (rfl)

/-- The window seminorm is the maximum of the two endpoint Gauss norms. -/
theorem windowSeminorm_apply (w : AnnulusWindow r) (f : OpenAnnulusRing K r) :
    windowSeminorm w f =
      max (laurentGaussNorm w.lower (f : ℤ → K))
        (laurentGaussNorm w.upper (f : ℤ → K)) := by
  rw [windowSeminorm_eq_norm, ClosedAnnulusRing.norm_def, coe_restrictToClosedAnnulus]

/-- The window seminorm of a Laurent monomial uses the larger of its two endpoint weights. -/
theorem windowSeminorm_monomial (w : AnnulusWindow r) (n : ℤ) (c : K) :
    windowSeminorm w (monomial n c) =
      max (‖c‖ * w.lower ^ n) (‖c‖ * w.upper ^ n) := by
  rw [windowSeminorm_eq_norm, restrictToClosedAnnulus_monomial, ClosedAnnulusRing.norm_monomial]

/-- Compact-window Gauss seminorms are submultiplicative. -/
theorem windowSeminorm_mul_le (w : AnnulusWindow r) (f g : OpenAnnulusRing K r) :
    windowSeminorm w (f * g) ≤ windowSeminorm w f * windowSeminorm w g := by
  simpa only [windowSeminorm_eq_norm, restrictFamily_apply, map_mul] using
    norm_mul_le (restrictFamily f w) (restrictFamily g w)

/-- Compact-window Gauss seminorms satisfy the ultrametric inequality. -/
theorem isNonarchimedean_windowSeminorm (w : AnnulusWindow r) :
    IsNonarchimedean (windowSeminorm (K := K) w) := by
  intro f g
  let φ : OpenAnnulusRing K r →ₐ[K] ClosedAnnulusRing K w.lower w.upper :=
    restrictToClosedAnnulus w.inner_lt w.lower_le_upper w.upper_lt_one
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
      norm_withSeminorms K (ClosedAnnulusRing K w.lower w.upper))
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at hp ⊢
  rw [hp, iInf_sigma]
  refine iInf_congr fun w ↦ ?_
  simp only [SeminormFamily.comp_apply, SeminormFamily.sigma, iInf_const]
  have hw : ((normSeminorm K (ClosedAnnulusRing K w.lower w.upper)).comp
      (LinearMap.proj w)).comp (restrictFamily (R := K) (r := r)).toLinearMap =
        windowSeminorm w := by
    ext f
    rw [Seminorm.comp_apply, Seminorm.comp_apply, LinearMap.proj_apply, AlgHom.toLinearMap_apply,
      restrictFamily_apply, windowSeminorm_eq_norm]
    rfl
  rw [hw]

end Seminorms

end OpenAnnulusRing

end TauCeti
