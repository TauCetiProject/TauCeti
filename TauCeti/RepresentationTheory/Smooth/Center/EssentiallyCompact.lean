/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Center.Distribution

/-!
# The smooth centre is the space of essentially compact invariant distributions

Let `G` be a topological group and `A` a commutative ring. A distribution `D` on `G`, an
`A`-linear map `C_c^∞(G, A) → A` (`TauCeti.LocallyConstantDistribution`), convolves a test
function `f` into the function

`(D * f)(x) = D(g ↦ f(g⁻¹ x))`

(`TauCeti.LocallyConstantDistribution.convolution`). The distribution is *essentially compact*
(`TauCeti.LocallyConstantDistribution.IsEssentiallyCompact`) when every `D * f` has compact
support, and *conjugation invariant* (`TauCeti.LocallyConstantDistribution.IsConjInvariant`)
when `D(f(g⁻¹ · g)) = D(f)` for all `g` and `f`. These distributions form the `A`-submodule
`TauCeti.LocallyConstantDistribution.essentiallyCompactInvariant A G`.

The distribution `z(f) = (z * f^∨)(1)` of an element `z` of the smooth centre `Z(G, A)`
(`TauCeti.SmoothCenter.toDistribution`) is conjugation invariant and essentially compact, since
`toDistribution z * f` is the test function `z * f`
(`TauCeti.SmoothCenter.convolution_toDistribution`). The main result is the converse, for a
locally profinite group `G` and any commutative ring `A`: the realization identifies the smooth
centre with the essentially compact invariant distributions
(`TauCeti.SmoothCenter.range_toDistribution`, `TauCeti.SmoothCenter.toDistributionEquiv`),

`Z(G, A) ≃ {D | D conjugation invariant and essentially compact}`.

The inverse (`TauCeti.SmoothCenter.ofDistribution`) is Bernstein's formula. For a compact open
subgroup `K`, essential compactness makes `x ↦ D(1_{xK})` finitely supported on `G ⧸ K`, giving the
element `∑_{xK} D(1_{xK}) [xK]` of `A[G ⧸ K]`
(`TauCeti.LocallyConstantDistribution.cosetValues`). On a vector `v` fixed by `K` the element of
the centre attached to `D` acts as

`z_V(v) = ∑_{xK ∈ G ⧸ K} D(1_{xK}) x v`

(`TauCeti.SmoothCenter.ofDistribution_app_apply`). Three facts make this a well-defined element of
the centre.

* On a test function `F` fixed by `K` under left translation, `D * F = ∑_{xK} D(1_{xK}) λ_x F`
  (`TauCeti.LocallyConstantDistribution.convolution_eq_cosetLift`), because `g ↦ F(g⁻¹ y)` is
  constant on the cosets `gK`. This needs only linearity of `D`.
* Conjugation invariance makes `D * ·` commute with left translation
  (`TauCeti.LocallyConstantDistribution.IsConjInvariant.convolution_compactlySupportedRep`).
* Applying both to the coset indicators shows that the coset elements of a smaller level `K'` map
  to those of `K`, so the formula does not depend on `K`, and that it is `G`-equivariant.

No invertibility of pro-orders in `A` is needed, in contrast to the description of `Z(G, A)` as an
inverse limit of centres of Hecke algebras (`TauCeti.SmoothCenter.levelCenterEquiv`).

## Main definitions

* `TauCeti.LocallyConstantDistribution.convolution`: `(D * f)(x) = D(g ↦ f(g⁻¹ x))`.
* `TauCeti.LocallyConstantDistribution.IsConjInvariant`,
  `TauCeti.LocallyConstantDistribution.IsEssentiallyCompact`,
  `TauCeti.LocallyConstantDistribution.essentiallyCompactInvariant`: invariant and essentially
  compact distributions.
* `TauCeti.LocallyConstantDistribution.cosetValues`: the element `∑_{xK} D(1_{xK}) [xK]` of
  `A[G ⧸ K]`.
* `TauCeti.SmoothCenter.ofDistribution`: the element of the smooth centre attached to an
  essentially compact invariant distribution.
* `TauCeti.SmoothCenter.toDistributionEquiv`: the isomorphism of `Z(G, A)` with the essentially
  compact invariant distributions.

## Main results

* `TauCeti.SmoothCenter.convolution_toDistribution`: `toDistribution z * f = z * f`.
* `TauCeti.SmoothCenter.ofDistribution_app_apply`: `z_V(v) = ∑_{xK} D(1_{xK}) x v` for `v` fixed
  by `K`.
* `TauCeti.SmoothCenter.convolution_ofDistribution`,
  `TauCeti.SmoothCenter.toDistribution_ofDistribution`: the element attached to `D` convolves by
  `D` and has distribution `D`.
* `TauCeti.SmoothCenter.range_toDistribution`: the image of the distribution realization is the
  submodule of essentially compact invariant distributions.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.8, p. 8 (the centre as essentially compact invariant
  distributions).
* D. Hansen, *Excursion operators and the stable Bernstein center*, Forum of Mathematics, Pi 14
  (2026), e10, §1.1, pp. 1–2 (the smooth Bernstein centre realized as essentially compact
  invariant distributions, with the convention `z(f) = (z * f^∨)(1)`).
-/

public section

noncomputable section

open CategoryTheory Representation LocallyConstant MonoidAlgebra

universe u v

namespace TauCeti

variable {A : Type u} {G : Type v} [Group G] [TopologicalSpace G]

namespace LocallyConstantDistribution

section TopologicalGroup

variable [CommSemiring A] [IsTopologicalGroup G]

/-! ### Convolution with a test function -/

/-- **The convolution of a distribution with a test function**: the function
`(D * f)(x) = D(g ↦ f(g⁻¹ x))` on `G`. -/
def convolution (D : LocallyConstantDistribution A G A) (f : compactlySupported A G A) : G → A :=
  fun x ↦ D (compactlySupported.congrLeftₗ A A (Homeomorph.inv G)
    (compactlySupportedRightRep A G A x f))

/-- The value of `D * f` at `x` is `D` applied to `g ↦ f(g⁻¹ x)`, the transport along inversion
of the right translate `g ↦ f(g x)`. -/
theorem convolution_apply (D : LocallyConstantDistribution A G A) (f : compactlySupported A G A)
    (x : G) :
    D.convolution f x = D (compactlySupported.congrLeftₗ A A (Homeomorph.inv G)
      (compactlySupportedRightRep A G A x f)) :=
  (rfl)

/-- The value of `D * f` at `x` is `D(k)` for any test function `k` with `k(g) = f(g⁻¹ x)`. -/
theorem convolution_apply_of_forall_eq (D : LocallyConstantDistribution A G A)
    {f k : compactlySupported A G A} {x : G}
    (hk : ∀ g, (k : LocallyConstant G A) g = (f : LocallyConstant G A) (g⁻¹ * x)) :
    D.convolution f x = D k := by
  rw [convolution_apply]
  congr 1
  exact compactlySupported.ext fun g ↦ by simp [hk]

/-- Convolution is linear in the distribution: `(D + D') * f = D * f + D' * f`. -/
@[simp]
theorem add_convolution (D D' : LocallyConstantDistribution A G A)
    (f : compactlySupported A G A) :
    (D + D').convolution f = D.convolution f + D'.convolution f :=
  (rfl)

/-- Convolution is linear in the distribution: `(c D) * f = c (D * f)`. -/
@[simp]
theorem smul_convolution (c : A) (D : LocallyConstantDistribution A G A)
    (f : compactlySupported A G A) :
    (c • D).convolution f = c • D.convolution f :=
  (rfl)

/-! ### Invariant and essentially compact distributions -/

/-- A distribution is **conjugation invariant** if `D(f(g⁻¹ · g)) = D(f)` for every `g ∈ G` and
every test function `f`. -/
def IsConjInvariant (D : LocallyConstantDistribution A G A) : Prop :=
  ∀ (g : G) (f : compactlySupported A G A),
    D (compactlySupportedRep A (ConjAct G) G A (ConjAct.toConjAct g) f) = D f

/-- A distribution is **essentially compact** if its convolution `D * f` with every test function
has compact support. -/
def IsEssentiallyCompact (D : LocallyConstantDistribution A G A) : Prop :=
  ∀ f : compactlySupported A G A, HasCompactSupport (D.convolution f)

variable (A G) in
/-- The `A`-submodule of conjugation invariant, essentially compact distributions on `G`. -/
def essentiallyCompactInvariant : Submodule A (LocallyConstantDistribution A G A) where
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
theorem mem_essentiallyCompactInvariant {D : LocallyConstantDistribution A G A} :
    D ∈ essentiallyCompactInvariant A G ↔ D.IsConjInvariant ∧ D.IsEssentiallyCompact :=
  Iff.rfl

/-- **Convolution by an invariant distribution commutes with left translation**:
`D * (λ_g F) = λ_g (D * F)`, that is `(D * F(g⁻¹ ·))(x) = (D * F)(g⁻¹ x)`. -/
theorem IsConjInvariant.convolution_compactlySupportedRep {D : LocallyConstantDistribution A G A}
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
theorem convolution_cosetIndicator_single_one (D : LocallyConstantDistribution A G A) (x : G) :
    D.convolution (cosetIndicator A K hK (single ((1 : G) : G ⧸ (K : Subgroup G)) 1)) x =
      D (cosetIndicator A K hK (single (x : G ⧸ (K : Subgroup G)) 1)) := by
  classical
  refine D.convolution_apply_of_forall_eq fun g ↦ ?_
  simp only [cosetIndicator_apply, coeff_single, Finsupp.single_apply, QuotientGroup.eq]
  exact if_congr ⟨fun h ↦ by simpa using inv_mem h, fun h ↦ by simpa using inv_mem h⟩ rfl rfl

/-- For an essentially compact distribution `D`, the values `D(1_{xK})` on the cosets of a compact
open subgroup `K` vanish outside finitely many cosets. -/
theorem IsEssentiallyCompact.finite_support_cosetIndicator
    {D : LocallyConstantDistribution A G A} (hD : D.IsEssentiallyCompact) :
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
      (compactlySupportedRightRep A G A y F))).2 fun k hk g ↦ by
    simpa [mul_assoc] using hFK k⁻¹ (inv_mem hk) (g⁻¹ * y)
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

namespace SmoothCenter

open LocallyConstantDistribution

variable [CommRing A]

/-! ### The distribution of a central element is invariant and essentially compact -/

section TopologicalGroup

variable [IsTopologicalGroup G]

/-- **The convolution of the distribution of `z` is central convolution by `z`**:
`toDistribution z * f = z * f`. -/
theorem convolution_toDistribution (z : SmoothCenter.{max u v} A G)
    (f : compactlySupported A G A) :
    (toDistribution z).convolution f = ⇑(convolution z f : LocallyConstant G A) :=
  funext fun x ↦ (convolution_apply_eq_toDistribution z f x fun g ↦ by simp).symm

/-- The distribution of an element of the smooth centre is conjugation invariant. -/
theorem isConjInvariant_toDistribution (z : SmoothCenter.{max u v} A G) :
    (toDistribution z).IsConjInvariant :=
  toDistribution_conj z

/-- The distribution of an element of the smooth centre is essentially compact. -/
theorem isEssentiallyCompact_toDistribution (z : SmoothCenter.{max u v} A G) :
    (toDistribution z).IsEssentiallyCompact := fun f ↦ by
  rw [convolution_toDistribution]
  exact mem_compactlySupported.1 (convolution z f).property

end TopologicalGroup

/-! ### The element of the centre attached to an invariant essentially compact distribution -/

section OfDistribution

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]
  {D : LocallyConstantDistribution A G A}

/-- Every vector of a smooth representation is fixed by a compact open subgroup. -/
private theorem exists_level (V : SmoothRep.{max u v} A G) (v : V.obj) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ (K : Subgroup G) ≤ V.obj.ρ.stabilizer v :=
  mem_smoothVectors_iff_exists_isCompact_openSubgroup.1 (IsSmooth.mem_smoothVectors v)

/-- The action of `D` on a vector `v`, through a chosen compact open subgroup `K` fixing `v`:
`∑_{xK} D(1_{xK}) x v`. -/
private def distribFun (hD : D.IsEssentiallyCompact) (V : SmoothRep.{max u v} A G) (v : V.obj) :
    V.obj :=
  V.obj.ρ.cosetLift _ v (exists_level V v).choose_spec.2
    (D.cosetValues (exists_level V v).choose_spec.1 hD)

variable (hconj : D.IsConjInvariant) (hD : D.IsEssentiallyCompact)
include hconj

/-- **The action of `D` on a translate of a vector fixed by a compact open subgroup**: for an
intertwining map `ψ : A[G ⧸ K] → V`, the action of `D` on `ψ (gK)` is `g ψ(∑_{xK} D(1_{xK}) [xK])`.
Every other property of the action follows from this. -/
private theorem distribFun_apply (V : SmoothRep.{max u v} A G) {K : OpenSubgroup G}
    (hK : IsCompact (K : Set G))
    (ψ : IntertwiningMap (ofMulAction A G (G ⧸ (K : Subgroup G))) V.obj.ρ) (g : G) :
    distribFun hD V (ψ (single (g : G ⧸ (K : Subgroup G)) 1)) =
      V.obj.ρ g (ψ (D.cosetValues hK hD)) := by
  set w := ψ (single (g : G ⧸ (K : Subgroup G)) 1)
  obtain ⟨hK₀, h₀⟩ := (exists_level V w).choose_spec
  set K₀ := (exists_level V w).choose
  -- A compact open subgroup `K₁` below `K₀` and the stabilizer of the coset `gK`.
  obtain ⟨K₁, hK₁, h₁⟩ := (Subgroup.isOpen_iff_exists_isCompact_openSubgroup_le
    ((K₀ : Subgroup G) ⊓ (ofMulAction A G (G ⧸ (K : Subgroup G))).stabilizer
      (single (g : G ⧸ (K : Subgroup G)) 1))).1
    (K₀.isOpen.inter (IsSmooth.isOpen_stabilizer _))
  have h₁₀ : (K₁ : Subgroup G) ≤
      (ofMulAction A G (G ⧸ (K₀ : Subgroup G))).stabilizer
        (single ((1 : G) : G ⧸ (K₀ : Subgroup G)) 1) :=
    fun x hx ↦ le_stabilizer_ofMulAction_single_one A _ (h₁ hx).left
  have h₁g : (K₁ : Subgroup G) ≤ (ofMulAction A G (G ⧸ (K : Subgroup G))).stabilizer
      (single (g : G ⧸ (K : Subgroup G)) 1) :=
    fun x hx ↦ (h₁ hx).right
  -- The two factorizations of the intertwining map `A[G ⧸ K₁] → V` sending `K₁` to `w`.
  have hφ : (V.obj.ρ.cosetLift _ w h₀).comp
      ((ofMulAction A G (G ⧸ (K₀ : Subgroup G))).cosetLift _ _ h₁₀) =
      ψ.comp ((ofMulAction A G (G ⧸ (K : Subgroup G))).cosetLift _ _ h₁g) := by
    ext1
    simp [w]
  calc distribFun hD V w
      = V.obj.ρ.cosetLift _ w h₀ (D.cosetValues hK₀ hD) := rfl
    _ = ψ ((ofMulAction A G (G ⧸ (K : Subgroup G))).cosetLift _ _ h₁g
          (D.cosetValues hK₁ hD)) := by
      have hT := cosetLift_cosetValues hK₀ hD hconj hK₁ 1 h₁₀
      rw [map_one, one_apply_eq_self] at hT
      rw [← hT]
      exact congr($hφ _)
    _ = V.obj.ρ g (ψ (D.cosetValues hK hD)) := by
      rw [cosetLift_cosetValues hK hD hconj hK₁ g h₁g, IntertwiningMap.isIntertwining]

/-- The action of `D` on a vector `v` fixed by any compact open subgroup `K` is
`∑_{xK} D(1_{xK}) x v`. -/
private theorem distribFun_eq (V : SmoothRep.{max u v} A G) {K : OpenSubgroup G}
    (hK : IsCompact (K : Set G)) {v : V.obj} (hv : (K : Subgroup G) ≤ V.obj.ρ.stabilizer v) :
    distribFun hD V v = V.obj.ρ.cosetLift _ v hv (D.cosetValues hK hD) := by
  simpa using distribFun_apply hconj hD V hK (V.obj.ρ.cosetLift _ v hv) 1

/-- The action of `D` on a smooth representation, an intertwining endomorphism. -/
private def distribHom (V : SmoothRep.{max u v} A G) : IntertwiningMap V.obj.ρ V.obj.ρ where
  toFun := distribFun hD V
  map_add' v w := by
    obtain ⟨K, hK, hKvw⟩ := (Subgroup.isOpen_iff_exists_isCompact_openSubgroup_le
      (V.obj.ρ.stabilizer v ⊓ V.obj.ρ.stabilizer w)).1
      ((IsSmooth.isOpen_stabilizer v).inter (IsSmooth.isOpen_stabilizer w))
    have hv : (K : Subgroup G) ≤ V.obj.ρ.stabilizer v := fun x hx ↦ (hKvw hx).left
    have hw : (K : Subgroup G) ≤ V.obj.ρ.stabilizer w := fun x hx ↦ (hKvw hx).right
    simpa [distribFun_eq hconj hD V hK hv, distribFun_eq hconj hD V hK hw]
      using distribFun_apply hconj hD V hK
        (V.obj.ρ.cosetLift _ v hv + V.obj.ρ.cosetLift _ w hw) 1
  map_smul' a v := by
    obtain ⟨K, hK, hv⟩ := exists_level V v
    simpa [distribFun_eq hconj hD V hK hv]
      using distribFun_apply hconj hD V hK (a • V.obj.ρ.cosetLift _ v hv) 1
  isIntertwining' g := LinearMap.ext fun v ↦ by
    obtain ⟨K, hK, hv⟩ := exists_level V v
    simpa [distribFun_eq hconj hD V hK hv]
      using distribFun_apply hconj hD V hK (V.obj.ρ.cosetLift _ v hv) g

/-- **The element of the smooth centre attached to an invariant essentially compact
distribution** `D`: on a vector `v` fixed by a compact open subgroup `K` it acts as
`∑_{xK} D(1_{xK}) x v` (`TauCeti.SmoothCenter.ofDistribution_app_apply`). Its distribution is `D`
(`TauCeti.SmoothCenter.toDistribution_ofDistribution`). -/
def ofDistribution : SmoothCenter.{max u v} A G :=
  .of
    { app V := ObjectProperty.homMk (Rep.ofHom (distribHom hconj hD V))
      naturality V W f := by
        ext v
        obtain ⟨K, hK, hv⟩ := exists_level V v
        have := distribFun_apply hconj hD W hK (f.hom.hom.comp (V.obj.ρ.cosetLift _ v hv)) 1
        simpa [distribHom, distribFun_eq hconj hD V hK hv] using this }

/-- **Bernstein's formula for the action of a distribution**: on a vector `v` fixed by a compact
open subgroup `K`, the element of the centre attached to `D` acts as `∑_{xK} D(1_{xK}) x v`, the
image of the coset values of `D` under `A[G ⧸ K] → V`, `xK ↦ x v`. -/
theorem ofDistribution_app_apply (V : SmoothRep.{max u v} A G) {K : OpenSubgroup G}
    (hK : IsCompact (K : Set G)) {v : V.obj} (hv : (K : Subgroup G) ≤ V.obj.ρ.stabilizer v) :
    ((ofDistribution hconj hD).app V).hom.hom v =
      V.obj.ρ.cosetLift _ v hv (D.cosetValues hK hD) :=
  distribFun_eq hconj hD V hK hv

/-- **The element of the centre attached to `D` convolves by `D`**: `ofDistribution D * f = D * f`.
-/
theorem convolution_ofDistribution (f : compactlySupported A G A) :
    ⇑(convolution (ofDistribution hconj hD) f : LocallyConstant G A) = D.convolution f := by
  obtain ⟨K, hK, hf⟩ := exists_level (SmoothRep.of (compactlySupportedRep A G G A)) f
  rw [convolution_apply, ofDistribution_app_apply hconj hD _ hK hf,
    convolution_eq_cosetLift hK hD hf]

/-- **The distribution of the element of the centre attached to `D` is `D`.** -/
@[simp]
theorem toDistribution_ofDistribution : toDistribution (ofDistribution hconj hD) = D :=
  LocallyConstantDistribution.ext fun f ↦ by
    rw [toDistribution_apply, convolution_ofDistribution]
    exact D.convolution_apply_of_forall_eq fun g ↦ by simp

omit hconj in
/-- The element of the centre attached to the distribution of `z` is `z`. -/
@[simp]
theorem ofDistribution_toDistribution (z : SmoothCenter.{max u v} A G) :
    ofDistribution (isConjInvariant_toDistribution z) (isEssentiallyCompact_toDistribution z) =
      z :=
  toDistribution_injective (toDistribution_ofDistribution _ _)

end OfDistribution

/-! ### The image of the distribution realization -/

section Range

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]

/-- **The smooth centre is the space of essentially compact invariant distributions**: on a locally
profinite group, the distributions of the elements of `Z(G, A)` are exactly the conjugation
invariant, essentially compact distributions. -/
theorem range_toDistribution :
    LinearMap.range (toDistribution (A := A) (G := G)) = essentiallyCompactInvariant A G :=
  le_antisymm
    (LinearMap.range_le_iff_comap.2 <| Submodule.eq_top_iff'.2 fun z ↦
      ⟨isConjInvariant_toDistribution z, isEssentiallyCompact_toDistribution z⟩)
    fun _ hD ↦ ⟨ofDistribution hD.1 hD.2, toDistribution_ofDistribution hD.1 hD.2⟩

variable (A G) in
/-- **The distribution realization of the smooth centre**: on a locally profinite group, `z ↦ z(·)`,
`z(f) = (z * f^∨)(1)`, is an isomorphism from `Z(G, A)` onto the conjugation invariant,
essentially compact distributions on `G`. Its inverse is `TauCeti.SmoothCenter.ofDistribution`. -/
def toDistributionEquiv :
    SmoothCenter.{max u v} A G ≃ₗ[A] essentiallyCompactInvariant A G :=
  (LinearEquiv.ofInjective _ toDistribution_injective).trans
    (LinearEquiv.ofEq _ _ range_toDistribution)

/-- `toDistributionEquiv` sends `z` to its distribution. -/
@[simp]
theorem coe_toDistributionEquiv_apply (z : SmoothCenter.{max u v} A G) :
    (toDistributionEquiv A G z : LocallyConstantDistribution A G A) = toDistribution z :=
  (rfl)

/-- The inverse of `toDistributionEquiv` attaches to `D` its element of the centre. -/
@[simp]
theorem toDistributionEquiv_symm_apply (D : essentiallyCompactInvariant A G) :
    (toDistributionEquiv A G).symm D =
      ofDistribution (mem_essentiallyCompactInvariant.1 D.property).1
        (mem_essentiallyCompactInvariant.1 D.property).2 :=
  (toDistributionEquiv A G).symm_apply_eq.2 <| Subtype.ext
    (toDistribution_ofDistribution _ _).symm

end Range

end SmoothCenter

end TauCeti
