/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.ConvIndicator
public import TauCeti.Topology.LocallyConstant.Distribution.Basic

/-!
# Convolution of distributions with test functions

Let `G` be a topological group, `A` a commutative semiring and `M` an `A`-module. A distribution
`D` on `G` with values in `M`, an `A`-linear map `C_c^∞(G, A) → M`
(`TauCeti.LocallyConstantDistribution`), convolves a test function `f` into the function

`(D * f)(x) = D(g ↦ f(g⁻¹ x))`

(`TauCeti.LocallyConstantDistribution.convolution`), linear in `D` and in `f`. The distribution is
*essentially compact* (`TauCeti.LocallyConstantDistribution.IsEssentiallyCompact`) when every
`D * f` has compact support, and *conjugation invariant*
(`TauCeti.LocallyConstantDistribution.IsConjInvariant`) when `D(f(g⁻¹ · g)) = D(f)` for all `g`
and `f`. These distributions form the `A`-submodule
`TauCeti.LocallyConstantDistribution.essentiallyCompactInvariant A G M`. Conjugation invariance
makes `D * ·` commute with left translation
(`TauCeti.LocallyConstantDistribution.IsConjInvariant.convolution_compactlySupportedRep`).

For a scalar distribution `D` and a compact open subgroup `K`, essential compactness makes
`x ↦ D(1_{xK})` finitely supported on `G ⧸ K`, giving the element `∑_{xK} D(1_{xK}) [xK]` of
`A[G ⧸ K]` (`TauCeti.LocallyConstantDistribution.cosetValues`). On a test function `F` fixed by
`K` under left translation, `D * F = ∑_{xK} D(1_{xK}) λ_x F`
(`TauCeti.LocallyConstantDistribution.convolution_eq_cosetLift`), because `g ↦ F(g⁻¹ y)` is
constant on the cosets `gK`. For an invariant `D`, applying this to the coset indicators shows that
the coset values are compatible across levels and with translation
(`TauCeti.LocallyConstantDistribution.cosetLift_cosetValues`).

## Main definitions

* `TauCeti.LocallyConstantDistribution.convolution`: `(D * f)(x) = D(g ↦ f(g⁻¹ x))`.
* `TauCeti.LocallyConstantDistribution.IsConjInvariant`,
  `TauCeti.LocallyConstantDistribution.IsEssentiallyCompact`,
  `TauCeti.LocallyConstantDistribution.essentiallyCompactInvariant`: invariant and essentially
  compact distributions.
* `TauCeti.LocallyConstantDistribution.cosetValues`: the element `∑_{xK} D(1_{xK}) [xK]` of
  `A[G ⧸ K]`.

## Main results

* `TauCeti.LocallyConstantDistribution.convolution_eq_cosetLift`:
  `D * F = ∑_{xK} D(1_{xK}) λ_x F` for `F` fixed by `K`.
* `TauCeti.LocallyConstantDistribution.cosetLift_cosetValues`: the coset values of an invariant
  essentially compact distribution are compatible across levels and with translation.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.8, p. 8 (essentially compact invariant distributions).
-/

public section

noncomputable section

open Representation LocallyConstant MonoidAlgebra

namespace TauCeti

variable {A G M : Type*} [Group G] [TopologicalSpace G]

namespace LocallyConstantDistribution

section TopologicalGroup

variable [CommSemiring A] [IsTopologicalGroup G] [AddCommMonoid M] [Module A M]

/-! ### Convolution with a test function -/

/-- **The convolution of a distribution with a test function**: the function
`(D * f)(x) = D(g ↦ f(g⁻¹ x))` on `G`. -/
def convolution (D : LocallyConstantDistribution A G M) (f : compactlySupported A G A) : G → M :=
  fun x ↦ D (compactlySupported.congrLeftₗ A A (Homeomorph.inv G)
    (compactlySupportedRightRep A G A x f))

/-- The value of `D * f` at `x` is `D` applied to `g ↦ f(g⁻¹ x)`, the transport along inversion
of the right translate `g ↦ f(g x)`. -/
theorem convolution_apply (D : LocallyConstantDistribution A G M) (f : compactlySupported A G A)
    (x : G) :
    D.convolution f x = D (compactlySupported.congrLeftₗ A A (Homeomorph.inv G)
      (compactlySupportedRightRep A G A x f)) :=
  (rfl)

/-- The value of `D * f` at `x` is `D(k)` for any test function `k` with `k(g) = f(g⁻¹ x)`. -/
theorem convolution_apply_of_forall_eq (D : LocallyConstantDistribution A G M)
    {f k : compactlySupported A G A} {x : G}
    (hk : ∀ g, (k : LocallyConstant G A) g = (f : LocallyConstant G A) (g⁻¹ * x)) :
    D.convolution f x = D k := by
  rw [convolution_apply]
  congr 1
  exact compactlySupported.ext fun g ↦ by simp [hk]

/-- The zero distribution convolves every test function to zero: `0 * f = 0`. -/
@[simp]
theorem zero_convolution (f : compactlySupported A G A) :
    (0 : LocallyConstantDistribution A G M).convolution f = 0 :=
  (rfl)

/-- Every distribution convolves the zero test function to zero: `D * 0 = 0`. -/
@[simp]
theorem convolution_zero (D : LocallyConstantDistribution A G M) :
    D.convolution 0 = 0 :=
  funext fun x ↦ by simp only [convolution_apply, map_zero, Pi.zero_apply]

/-- Convolution is linear in the distribution: `(D + D') * f = D * f + D' * f`. -/
@[simp]
theorem add_convolution (D D' : LocallyConstantDistribution A G M)
    (f : compactlySupported A G A) :
    (D + D').convolution f = D.convolution f + D'.convolution f :=
  (rfl)

/-- Convolution is linear in the distribution: `(c D) * f = c (D * f)`. -/
@[simp]
theorem smul_convolution (c : A) (D : LocallyConstantDistribution A G M)
    (f : compactlySupported A G A) :
    (c • D).convolution f = c • D.convolution f :=
  (rfl)

/-- Convolution is linear in the test function: `D * (f + f') = D * f + D * f'`. -/
@[simp]
theorem convolution_add (D : LocallyConstantDistribution A G M)
    (f f' : compactlySupported A G A) :
    D.convolution (f + f') = D.convolution f + D.convolution f' :=
  funext fun x ↦ by simp only [convolution_apply, map_add, Pi.add_apply]

/-- Convolution is linear in the test function: `D * (c f) = c (D * f)`. -/
@[simp]
theorem convolution_smul (D : LocallyConstantDistribution A G M) (c : A)
    (f : compactlySupported A G A) :
    D.convolution (c • f) = c • D.convolution f :=
  funext fun x ↦ by simp only [convolution_apply, map_smul, Pi.smul_apply]

/-! ### Invariant and essentially compact distributions -/

/-- A distribution is **conjugation invariant** if `D(f(g⁻¹ · g)) = D(f)` for every `g ∈ G` and
every test function `f`. -/
def IsConjInvariant (D : LocallyConstantDistribution A G M) : Prop :=
  ∀ (g : G) (f : compactlySupported A G A),
    D (compactlySupportedRep A (ConjAct G) G A (ConjAct.toConjAct g) f) = D f

/-- A distribution is **essentially compact** if its convolution `D * f` with every test function
has compact support. -/
def IsEssentiallyCompact (D : LocallyConstantDistribution A G M) : Prop :=
  ∀ f : compactlySupported A G A, HasCompactSupport (D.convolution f)

/-- `D` is conjugation invariant if and only if `D(f(g⁻¹ · g)) = D(f)` for all `g` and `f`. -/
theorem isConjInvariant_iff {D : LocallyConstantDistribution A G M} :
    D.IsConjInvariant ↔ ∀ (g : G) (f : compactlySupported A G A),
      D (compactlySupportedRep A (ConjAct G) G A (ConjAct.toConjAct g) f) = D f :=
  Iff.rfl

/-- `D` is essentially compact if and only if every `D * f` has compact support. -/
theorem isEssentiallyCompact_iff {D : LocallyConstantDistribution A G M} :
    D.IsEssentiallyCompact ↔ ∀ f : compactlySupported A G A, HasCompactSupport (D.convolution f) :=
  Iff.rfl

variable (A G M) in
/-- The `A`-submodule of conjugation invariant, essentially compact distributions on `G`. -/
def essentiallyCompactInvariant : Submodule A (LocallyConstantDistribution A G M) where
  carrier := {D | D.IsConjInvariant ∧ D.IsEssentiallyCompact}
  add_mem' {D D'} hD hD' :=
    ⟨fun g f ↦ by simp [add_apply, hD.1 g f, hD'.1 g f], fun f ↦ by
      rw [add_convolution]
      exact (hD.2 f).add (hD'.2 f)⟩
  zero_mem' := ⟨fun _ _ ↦ by simp [zero_apply], fun _ ↦ HasCompactSupport.zero⟩
  smul_mem' c D hD :=
    ⟨fun g f ↦ by simp [smul_scalar_apply, hD.1 g f], fun f ↦ by
      rw [smul_convolution]
      exact (hD.2 f).mono (Function.support_const_smul_subset c _)⟩

@[simp]
theorem mem_essentiallyCompactInvariant {D : LocallyConstantDistribution A G M} :
    D ∈ essentiallyCompactInvariant A G M ↔ D.IsConjInvariant ∧ D.IsEssentiallyCompact :=
  Iff.rfl

/-- **Convolution by an invariant distribution commutes with left translation**:
`D * (λ_g F) = λ_g (D * F)`, that is `(D * F(g⁻¹ ·))(x) = (D * F)(g⁻¹ x)`. -/
theorem IsConjInvariant.convolution_compactlySupportedRep {D : LocallyConstantDistribution A G M}
    (hD : D.IsConjInvariant) (g : G) (F : compactlySupported A G A) :
    D.convolution (compactlySupportedRep A G G A g F) = fun x ↦ D.convolution F (g⁻¹ * x) := by
  funext x
  -- `h ↦ F(g⁻¹ h⁻¹ x)` is the conjugate by `g` of `h ↦ F(h⁻¹ g⁻¹ x)`.
  rw [D.convolution_apply_of_forall_eq (k := compactlySupportedRep A (ConjAct G) G A
      (ConjAct.toConjAct g) (compactlySupported.congrLeftₗ A A (Homeomorph.inv G)
        (compactlySupportedRightRep A G A (g⁻¹ * x) F))) fun h ↦ by
      simp [ConjAct.smul_def, mul_assoc],
    hD, convolution_apply]

/-! ### The coset values of an essentially compact distribution -/

section CosetValues

variable {K : OpenSubgroup G} (hK : IsCompact (K : Set G))

/-- The convolution of `D` with the indicator `1_K` takes the value `D(1_{xK})` at `x`. -/
theorem convolution_cosetIndicator_single_one (D : LocallyConstantDistribution A G M) (x : G) :
    D.convolution (cosetIndicator A K hK (single ((1 : G) : G ⧸ (K : Subgroup G)) 1)) x =
      D (cosetIndicator A K hK (single (x : G ⧸ (K : Subgroup G)) 1)) := by
  classical
  refine D.convolution_apply_of_forall_eq fun g ↦ ?_
  simp only [cosetIndicator_apply, coeff_single, Finsupp.single_apply, QuotientGroup.eq]
  exact if_congr ⟨fun h ↦ by simpa using inv_mem h, fun h ↦ by simpa using inv_mem h⟩ rfl rfl

/-- For an essentially compact distribution `D`, the values `D(1_{xK})` on the cosets of a compact
open subgroup `K` vanish outside finitely many cosets. -/
theorem IsEssentiallyCompact.finite_support_cosetIndicator
    {D : LocallyConstantDistribution A G M} (hD : D.IsEssentiallyCompact) :
    (Function.support fun q : G ⧸ (K : Subgroup G) ↦
      D (cosetIndicator A K hK (single q 1))).Finite :=
  -- The support lies in the image of the compact support of `D * 1_K`, finite in `G ⧸ K`.
  ((hD _).isCompact.image QuotientGroup.continuous_mk).finite_of_discrete.subset fun q hq ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨x, subset_tsupport _ <| by
      rwa [Function.mem_support, convolution_cosetIndicator_single_one hK], rfl⟩

/-- **The coset values of an essentially compact distribution**: for a compact open subgroup `K`,
the element `∑_{xK} D(1_{xK}) [xK]` of `A[G ⧸ K]`, where `1_{xK}` is the indicator of the coset
`xK`. -/
def cosetValues (D : LocallyConstantDistribution A G A) (hD : D.IsEssentiallyCompact) :
    A[G ⧸ (K : Subgroup G)] :=
  ofCoeff (Finsupp.ofSupportFinite _ (hD.finite_support_cosetIndicator hK))

variable {D : LocallyConstantDistribution A G A} (hD : D.IsEssentiallyCompact)

/-- The coefficient of `cosetValues` at the coset `q` is `D(1_q)`. -/
@[simp]
theorem coeff_cosetValues (q : G ⧸ (K : Subgroup G)) :
    (D.cosetValues hK hD).coeff q = D (cosetIndicator A K hK (single q 1)) := by
  simp [cosetValues, Finsupp.ofSupportFinite_coe]

/-- **A distribution on right `K`-invariant test functions**: `D(∑_q w_q 1_q) = ∑_q D(1_q) w_q`,
the pairing of `w ∈ A[G ⧸ K]` with the coset values of `D`. -/
theorem apply_cosetIndicator (w : A[G ⧸ (K : Subgroup G)]) :
    D (cosetIndicator A K hK w) = (D.cosetValues hK hD).coeff.sum fun q t ↦ t * w.coeff q := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w w' hw hw' => simp [hw, hw', mul_add, Finsupp.sum_add]
  | single q c =>
    classical
    rw [← mul_one c, ← smul_eq_mul, ← smul_single, map_smul, map_smul, smul_eq_mul,
      Finsupp.sum_eq_single q (fun q' _ hq' ↦ by simp [coeff_single, Ne.symm hq']) fun _ ↦ by simp]
    simp [coeff_single, mul_comm]

/-- **Convolution with a left `K`-invariant test function**: if `F` is fixed by left translation
by `K`, then `D * F = ∑_{xK} D(1_{xK}) λ_x F`, the image of the coset values of `D` under the map
`A[G ⧸ K] → C_c^∞(G, A)`, `xK ↦ λ_x F`. -/
theorem convolution_eq_cosetLift {F : compactlySupported A G A}
    (hF : (K : Subgroup G) ≤ (compactlySupportedRep A G G A).stabilizer F) :
    D.convolution F = ⇑((compactlySupportedRep A G G A).cosetLift _ F hF (D.cosetValues hK hD) :
      LocallyConstant G A) := by
  funext y
  have hFK (k : G) (hk : k ∈ K) (z : G) :
      (F : LocallyConstant G A) (k * z) = (F : LocallyConstant G A) z := by
    simpa using congr(($(mem_stabilizer.1 (hF (inv_mem hk))) : LocallyConstant G A) z)
  -- The test function `g ↦ F(g⁻¹ y)` is invariant under right translation by `K`, so it is the
  -- indicator combination of some `w ∈ A[G ⧸ K]`, with `w(gK) = F(g⁻¹ y)`.
  obtain ⟨w, hw⟩ := (mem_range_cosetIndicator_iff (hU := hK)
    (f := compactlySupported.congrLeftₗ A A (Homeomorph.inv G)
      (compactlySupportedRightRep A G A y F))).2 fun k hk ↦ compactlySupported.ext fun g ↦ by
    simpa [mul_assoc] using hFK k⁻¹ (inv_mem hk) (g⁻¹ * y)
  rw [IntertwiningMap.toLinearMap_apply] at hw
  have hw' (g : G) : w.coeff (g : G ⧸ (K : Subgroup G)) = (F : LocallyConstant G A) (g⁻¹ * y) := by
    simpa using congr(($hw : LocallyConstant G A) g)
  rw [convolution_apply, ← hw, apply_cosetIndicator hK hD]
  -- Both sides are the pairing of the coset values of `D` with `w`.
  induction D.cosetValues hK hD using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, Finsupp.sum_add_index', add_mul]
  | single q c =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    simp [coeff_single, Finsupp.sum_single_index, hw']

/-- **Convolution of a coset combination**: for a map of representations
`ψ : A[G ⧸ K] → C_c^∞(G, A)`, the image of the coset values of `D` is `D * ψ([K])`. -/
theorem coe_apply_cosetValues
    (ψ : IntertwiningMap (ofMulAction A G (G ⧸ (K : Subgroup G))) (compactlySupportedRep A G G A)) :
    ⇑(ψ (D.cosetValues hK hD) : LocallyConstant G A) =
      D.convolution (ψ (single ((1 : G) : G ⧸ (K : Subgroup G)) 1)) := by
  rw [convolution_eq_cosetLift hK hD ψ.le_stabilizer_apply_single_one, ← ψ.eq_cosetLift]

/-- **The coset values are compatible across levels and with translation.** For an invariant
essentially compact `D`, compact open subgroups `K'` and `K`, and `g ∈ G` such that `K'` fixes the
coset `gK`, the map `A[G ⧸ K'] → A[G ⧸ K]`, `xK' ↦ xgK`, sends the coset values of `D` at `K'` to
the translate by `g` of those at `K`. For `g = 1` and `K' ≤ K` this says that projecting the coset
values at `K'` to `G ⧸ K` gives those at `K`. -/
theorem cosetLift_cosetValues (hconj : D.IsConjInvariant) {K' : OpenSubgroup G}
    (hK' : IsCompact (K' : Set G)) (g : G)
    (hg : (K' : Subgroup G) ≤ (ofMulAction A G (G ⧸ (K : Subgroup G))).stabilizer
      (single (g : G ⧸ (K : Subgroup G)) 1)) :
    (ofMulAction A G (G ⧸ (K : Subgroup G))).cosetLift _ _ hg (D.cosetValues hK' hD) =
      ofMulAction A G (G ⧸ (K : Subgroup G)) g (D.cosetValues hK hD) := by
  have hgK : single (g : G ⧸ (K : Subgroup G)) (1 : A) =
      ofMulAction A G (G ⧸ (K : Subgroup G)) g (single ((1 : G) : G ⧸ (K : Subgroup G)) 1) := by
    simp [ofMulAction_single]
  have hL : ⇑(cosetIndicator A K hK ((ofMulAction A G (G ⧸ (K : Subgroup G))).cosetLift _ _ hg
      (D.cosetValues hK' hD)) : LocallyConstant G A) =
      D.convolution (cosetIndicator A K hK (single (g : G ⧸ (K : Subgroup G)) 1)) := by
    rw [← IntertwiningMap.comp_apply, coe_apply_cosetValues hK' hD]
    simp
  refine cosetIndicator_injective (hU := hK) <| Subtype.ext <| LocallyConstant.coe_injective ?_
  rw [hL, hgK, IntertwiningMap.isIntertwining, hconj.convolution_compactlySupportedRep,
    IntertwiningMap.isIntertwining, ← coe_apply_cosetValues hK hD (cosetIndicator A K hK)]
  funext x
  simp

end CosetValues

end TopologicalGroup

end LocallyConstantDistribution

end TauCeti
