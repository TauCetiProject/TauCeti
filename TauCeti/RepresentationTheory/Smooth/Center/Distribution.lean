/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Center.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.ConvIndicator
public import TauCeti.RepresentationTheory.Smooth.Hecke.Action
public import TauCeti.Topology.LocallyConstant.Distribution.Basic

/-!
# The smooth centre as invariant distributions

Let `G` be a topological group and `A` a commutative ring. The test functions `C_c^∞(G, A)` form a
smooth representation of `G` under left translation, `(λ_g f)(x) = f(g⁻¹ x)`
(`TauCeti.compactlySupportedRep`). An element `z` of the smooth centre `Z(G, A)`
(`TauCeti.SmoothCenter`) acts on it, and this action is the **central convolution**
`f ↦ z * f` (`TauCeti.SmoothCenter.convolution`), an `A`-algebra homomorphism
`Z(G, A) → End_A(C_c^∞(G, A))`. That `z * f` is again a test function is the *essential
compactness* of `z`. For `t` central in `G`, the element `δ_t` of the centre of `A[G]` convolves by
left translation by `t` (`TauCeti.SmoothCenter.convolution_ofCenter`).

Evaluating at the identity after inverting the argument gives the **distribution of `z`**
(`TauCeti.SmoothCenter.toDistribution`),

`z(f) = (z * f^∨)(1)`, where `f^∨(g) = f(g⁻¹)`,

an `A`-linear map from `Z(G, A)` to the distributions `Hom_A(C_c^∞(G, A), A)`. Central convolution
commutes with left translation, and by naturality with right translation, which is an endomorphism
of the left translation representation. Hence the distribution of `z`

* recovers central convolution: `(z * f)(x) = z(g ↦ f(g⁻¹ x))`
  (`TauCeti.SmoothCenter.convolution_apply_eq_toDistribution`);
* is invariant under conjugation of test functions, `z(f(g⁻¹ · g)) = z(f)`
  (`TauCeti.SmoothCenter.toDistribution_conj`);
* sends the unit to the Dirac distribution `δ₁` (`TauCeti.SmoothCenter.toDistribution_one`), the
  image of `δ_t` to the Dirac distribution at `t`
  (`TauCeti.SmoothCenter.toDistribution_ofCenter_single`), and products to iterated pairings,
  `(y z)(f) = y((z * f^∨)^∨)` (`TauCeti.SmoothCenter.toDistribution_mul`).

For a locally profinite group the realization is **faithful**
(`TauCeti.SmoothCenter.toDistribution_injective`): the permutation representations `A[G ⧸ U]`,
`U` compact open, detect the smooth centre, and `A[G ⧸ U]` embeds into the test functions, the
coset `g U` going to its indicator `1_{gU}`. So `Z(G, A)` is identified with an `A`-submodule of
the conjugation invariant, essentially compact distributions on `G`.

On a smooth representation `V` with Haar measure `μ`, central convolution is compatible with the
integrated action of test functions, `(z * f) · v = z_V (f · v)`
(`TauCeti.SmoothCenter.integratedAction_convolution_eq_app`), because `f ↦ f · v` is a map of
representations out of the test functions. This is how the centre acts on characters: on a
representation where `z` acts by a scalar `z_π`, the operator of `z * f` is `z_π` times that of
`f`.

## Main definitions

* `TauCeti.SmoothCenter.convolution`: the action `f ↦ z * f` of `Z(G, A)` on `C_c^∞(G, A)`.
* `TauCeti.SmoothCenter.toDistribution`: the distribution `f ↦ (z * f^∨)(1)` of `z`.

## Main results

* `TauCeti.SmoothCenter.convolution_compactlySupportedRep`,
  `TauCeti.SmoothCenter.convolution_compactlySupportedRep_op`,
  `TauCeti.SmoothCenter.convolution_conj`: central convolution commutes with left and right
  translation and with conjugation.
* `TauCeti.SmoothCenter.convolution_apply_eq_toDistribution`: `(z * f)(x) = z(g ↦ f(g⁻¹ x))`.
* `TauCeti.SmoothCenter.toDistribution_conj`: the distribution of `z` is conjugation invariant.
* `TauCeti.SmoothCenter.toDistribution_one`, `TauCeti.SmoothCenter.toDistribution_ofCenter_single`,
  `TauCeti.SmoothCenter.toDistribution_mul`: the unit gives `δ₁`, `δ_t` gives the Dirac
  distribution at `t`, and the distribution of a product is an iterated pairing.
* `TauCeti.SmoothCenter.convolution_injective`, `TauCeti.SmoothCenter.toDistribution_injective`:
  for a locally profinite group, `z` is determined by its central convolution, and by its
  distribution.
* `TauCeti.SmoothCenter.integratedAction_convolution_eq_app`: `(z * f) · v = z_V (f · v)`.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.8, p. 8 (the centre of the category of smooth representations).
* D. Hansen, *Excursion operators and the stable Bernstein center*, Forum of Mathematics, Pi 14
  (2026), e10, §1.1 and Lemma 2.3, pp. 1–2 and 6 (the realization of the centre by essentially
  compact invariant distributions, with the convention `z(f) = (z * f^∨)(1)`).
-/

public section

noncomputable section

open CategoryTheory Representation LocallyConstant MulOpposite

universe u v

namespace TauCeti.SmoothCenter

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]

section TopologicalGroup

variable [IsTopologicalGroup G]

/-! ### Central convolution of test functions -/

/-- **Central convolution of test functions.** An element `z` of the smooth centre acts on the
smooth representation `C_c^∞(G, A)` of `G` by left translation; this action `f ↦ z * f` is an
`A`-algebra homomorphism `Z(G, A) → End_A(C_c^∞(G, A))`. -/
def convolution :
    SmoothCenter.{max u v} A G →ₐ[A] Module.End A (compactlySupported A G A) where
  toFun z := (z.app (SmoothRep.of (compactlySupportedRep A G G A))).hom.hom.toLinearMap
  map_one' := LinearMap.ext fun _ ↦ by simp
  map_mul' z z' := LinearMap.ext fun f ↦ by
    simpa using congr(($(CatCenter.mul_app' z z'
      (SmoothRep.of (compactlySupportedRep A G G A)))).hom.hom f)
  map_zero' := LinearMap.ext fun _ ↦ by simp
  map_add' z z' := LinearMap.ext fun f ↦ by
    simp [← ObjectProperty.ι_map, Functor.map_add, Rep.add_hom]
  commutes' a := LinearMap.ext fun f ↦ by
    simpa using algebraMap_app_hom_hom_apply a (SmoothRep.of (compactlySupportedRep A G G A)) f

/-- Central convolution by `z` is the action of `z` on the left translation representation. -/
theorem convolution_apply (z : SmoothCenter.{max u v} A G) (f : compactlySupported A G A) :
    convolution z f = (z.app (SmoothRep.of (compactlySupportedRep A G G A))).hom.hom f :=
  (rfl)

/-- **Central convolution commutes with maps of representations.** For a map of representations
`ψ` from the test functions to a smooth representation `V`, `ψ (z * f) = z_V (ψ f)`. -/
theorem map_convolution (z : SmoothCenter.{max u v} A G) (V : SmoothRep.{max u v} A G)
    (ψ : IntertwiningMap (compactlySupportedRep A G G A) V.obj.ρ) (f : compactlySupported A G A) :
    ψ (convolution z f) = (z.app V).hom.hom (ψ f) := by
  simpa [convolution_apply] using (naturality_apply z
    (V := SmoothRep.of (compactlySupportedRep A G G A)) (W := V)
    (ObjectProperty.homMk (Rep.ofHom ψ)) f).symm

/-- **Central convolution commutes with left translation**: `z * (λ_g f) = λ_g (z * f)`. -/
theorem convolution_compactlySupportedRep (z : SmoothCenter.{max u v} A G) (g : G)
    (f : compactlySupported A G A) :
    convolution z (compactlySupportedRep A G G A g f) =
      compactlySupportedRep A G G A g (convolution z f) :=
  IntertwiningMap.isIntertwining _ _ (z.app (SmoothRep.of (compactlySupportedRep A G G A))).hom.hom
    g f

/-- **Central convolution commutes with right translation**:
`z * (f(· g⁻¹)) = (z * f)(· g⁻¹)`, writing right translation as the action of `gᵐᵒᵖ`. -/
theorem convolution_compactlySupportedRep_op (z : SmoothCenter.{max u v} A G) (g : Gᵐᵒᵖ)
    (f : compactlySupported A G A) :
    convolution z (compactlySupportedRep A Gᵐᵒᵖ G A g f) =
      compactlySupportedRep A Gᵐᵒᵖ G A g (convolution z f) :=
  -- Right translation commutes with left translation, so it is an endomorphism of the left
  -- translation representation, and `z` commutes with it by naturality.
  (map_convolution z (SmoothRep.of (compactlySupportedRep A G G A))
    ((compactlySupportedRep A Gᵐᵒᵖ G A g).intertwiningMap_of_isIntertwiningMap _ _ fun h f ↦
      compactlySupported.ext fun x ↦ by simp [smul_eq_mul_unop, mul_assoc]) f).symm

/-- Conjugation of a test function, `f ↦ f(g⁻¹ · g)`, is left translation by `g` after right
translation by `g`. -/
private theorem compactlySupportedRep_conjAct (g : G) (f : compactlySupported A G A) :
    compactlySupportedRep A (ConjAct G) G A (ConjAct.toConjAct g) f =
      compactlySupportedRep A G G A g (compactlySupportedRep A Gᵐᵒᵖ G A (op g⁻¹) f) :=
  compactlySupported.ext fun x ↦ by
    simp [ConjAct.smul_def, smul_eq_mul_unop, mul_assoc]

/-- **Central convolution commutes with conjugation**: `z * f(g⁻¹ · g) = (z * f)(g⁻¹ · g)`. -/
theorem convolution_conj (z : SmoothCenter.{max u v} A G) (g : G)
    (f : compactlySupported A G A) :
    convolution z (compactlySupportedRep A (ConjAct G) G A (ConjAct.toConjAct g) f) =
      compactlySupportedRep A (ConjAct G) G A (ConjAct.toConjAct g) (convolution z f) := by
  rw [compactlySupportedRep_conjAct, convolution_compactlySupportedRep,
    convolution_compactlySupportedRep_op, compactlySupportedRep_conjAct]

/-- A central element `c` of `A[G]`, as an element of the smooth centre, convolves test functions
by its action on the left translation representation; for `c = δ_t` with `t` central in `G`, this
is left translation by `t`. -/
@[simp]
theorem convolution_ofCenter (c : Subalgebra.center A (MonoidAlgebra A G))
    (f : compactlySupported A G A) :
    convolution (ofCenter c) f = (compactlySupportedRep A G G A).asAlgebraHom c f := by
  rw [convolution_apply, ofCenter_app_hom_hom_apply]

/-! ### The distribution of a central element -/

/-- **The distribution of a central element**: `z(f) = (z * f^∨)(1)`, where `f^∨(g) = f(g⁻¹)`.
This is an `A`-linear map from the smooth centre to the distributions on `G`. -/
def toDistribution : SmoothCenter.{max u v} A G →ₗ[A] LocallyConstantDistribution A G A where
  toFun z := (LocallyConstantDistribution.equivLinearMap A G A).symm <|
    compactlySupported.evalₗ A A 1 ∘ₗ convolution z ∘ₗ
      (compactlySupported.congrLeftₗ A A (Homeomorph.inv G)).toLinearMap
  map_add' z z' := LocallyConstantDistribution.ext fun f ↦ by simp
  map_smul' c z := LocallyConstantDistribution.ext fun f ↦ by simp

/-- The value of the distribution of `z` on `f` is `(z * f^∨)(1)`, where `f^∨(g) = f(g⁻¹)` is the
transport of `f` along inversion. -/
theorem toDistribution_apply (z : SmoothCenter.{max u v} A G) (f : compactlySupported A G A) :
    toDistribution z f = (convolution z
      (compactlySupported.congrLeftₗ A A (Homeomorph.inv G) f) : LocallyConstant G A) 1 := by
  simp [toDistribution]

/-- The value of the distribution of `z` on `f` is `(z * f^∨)(1)`, for any test function `f^∨`
with `f^∨(g) = f(g⁻¹)`. -/
theorem toDistribution_apply_of_forall_eq (z : SmoothCenter.{max u v} A G)
    {f fInv : compactlySupported A G A}
    (hf : ∀ g, (fInv : LocallyConstant G A) g = (f : LocallyConstant G A) g⁻¹) :
    toDistribution z f = (convolution z fInv : LocallyConstant G A) 1 := by
  rw [toDistribution_apply]
  congr
  exact compactlySupported.ext fun g ↦ by simp [hf]

/-- **The convolution formula**: `(z * f)(x) = z(g ↦ f(g⁻¹ x))`, for any test function `k` with
`k(g) = f(g⁻¹ x)`. -/
theorem convolution_apply_eq_toDistribution (z : SmoothCenter.{max u v} A G)
    (f : compactlySupported A G A) (x : G) {k : compactlySupported A G A}
    (hk : ∀ g, (k : LocallyConstant G A) g = (f : LocallyConstant G A) (g⁻¹ * x)) :
    (convolution z f : LocallyConstant G A) x = toDistribution z k := by
  -- `k^∨` is the right translate `g ↦ f(g x)` of `f`, and convolution commutes with it.
  rw [toDistribution_apply_of_forall_eq z (fInv := compactlySupportedRep A Gᵐᵒᵖ G A (op x⁻¹) f)
    (fun g ↦ by simp [hk, smul_eq_mul_unop]), convolution_compactlySupportedRep_op]
  simp [smul_eq_mul_unop]

/-- **The distribution of a central element is conjugation invariant**: `z(f(g⁻¹ · g)) = z(f)`. -/
theorem toDistribution_conj (z : SmoothCenter.{max u v} A G) (g : G)
    (f : compactlySupported A G A) :
    toDistribution z (compactlySupportedRep A (ConjAct G) G A (ConjAct.toConjAct g) f) =
      toDistribution z f := by
  rw [toDistribution_apply_of_forall_eq z (fInv := compactlySupportedRep A (ConjAct G) G A
    (ConjAct.toConjAct g) (compactlySupported.congrLeftₗ A A (Homeomorph.inv G) f))
    (fun x ↦ by simp), convolution_conj, toDistribution_apply]
  simp

/-- **The unit gives the Dirac distribution at the identity**: `1(f) = f(1)`. -/
@[simp]
theorem toDistribution_one :
    toDistribution (1 : SmoothCenter.{max u v} A G) = LocallyConstantDistribution.dirac A 1 :=
  LocallyConstantDistribution.ext fun f ↦ by
    simp [toDistribution_apply, LocallyConstantDistribution.dirac_apply]

/-- The scalar `a` of the smooth centre gives `a δ₁`. -/
@[simp]
theorem toDistribution_algebraMap (a : A) :
    toDistribution (algebraMap A (SmoothCenter.{max u v} A G) a) =
      a • LocallyConstantDistribution.dirac A 1 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, toDistribution_one]

/-- **The Dirac distribution at a point**: for `t ∈ G` with `δ_t` central in `A[G]`, for instance
`t` central in `G`, the distribution of `δ_t` is the Dirac distribution `f ↦ f(t)`. -/
theorem toDistribution_ofCenter_single {t : G}
    (ht : MonoidAlgebra.single t (1 : A) ∈ Subalgebra.center A (MonoidAlgebra A G)) :
    toDistribution (ofCenter ⟨MonoidAlgebra.single t 1, ht⟩ : SmoothCenter.{max u v} A G) =
      LocallyConstantDistribution.dirac A t :=
  LocallyConstantDistribution.ext fun f ↦ by
    simp [toDistribution_apply, LocallyConstantDistribution.dirac_apply]

/-- **The distribution of a product** is an iterated pairing: `(y z)(f) = y((z * f^∨)^∨)`. -/
theorem toDistribution_mul (y z : SmoothCenter.{max u v} A G) (f : compactlySupported A G A) :
    toDistribution (y * z) f = toDistribution y
      (compactlySupported.congrLeftₗ A A (Homeomorph.inv G)
        (convolution z (compactlySupported.congrLeftₗ A A (Homeomorph.inv G) f))) := by
  rw [toDistribution_apply, toDistribution_apply_of_forall_eq y
    (fInv := convolution z (compactlySupported.congrLeftₗ A A (Homeomorph.inv G) f))
    (fun g ↦ by simp), map_mul, mul_apply_eq_comp]

/-! ### The integrated action -/

/-- **Central convolution and the integrated action**: on a smooth representation `V` with Haar
measure `μ`, `(z * f) · v = z_V (f · v)`, as `f ↦ f · v` is a map of representations out of the
test functions. -/
theorem integratedAction_convolution_eq_app [T2Space G] (μ : HaarMeasureWithValues A G)
    (z : SmoothCenter.{max u v} A G) (V : SmoothRep.{max u v} A G) (f : compactlySupported A G A)
    (v : V.obj) :
    HaarMeasureWithValues.integratedAction μ V.obj.ρ (convolution z f) v =
      (z.app V).hom.hom (HaarMeasureWithValues.integratedAction μ V.obj.ρ f v) :=
  map_convolution z V
    (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      ((HaarMeasureWithValues.integratedAction μ V.obj.ρ).flip v)
      fun g f ↦ HaarMeasureWithValues.integratedAction_compactlySupportedRep μ V.obj.ρ g f v) f

/-! ### Permutation representations inside the test functions -/

/-- For a compact open subgroup `U`, the indicator `1_U` is invariant under left translation
by `U`. -/
private theorem le_stabilizer_convIndicator_one (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    (U : Subgroup G) ≤ (compactlySupportedRep A G G A).stabilizer (convIndicator A U hU 1) :=
  fun u hu ↦ mem_stabilizer.2 <| compactlySupported.ext fun x ↦ by
    classical
    have hx : u⁻¹ * x ∈ (U : Set G) ↔ x ∈ (U : Set G) :=
      (U : Subgroup G).mul_mem_cancel_left (inv_mem hu)
    simp only [compactlySupportedRep_apply_coe, smul_eq_mul, coe_convIndicator_one]
    rw [Set.indicator_apply, Set.indicator_apply]
    exact if_congr hx rfl rfl

/-- The embedding `A[G ⧸ U] → C_c^∞(G, A)` of representations, sending the coset `g U` to its
indicator `1_{gU}`. -/
private def cosetIndicator (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    IntertwiningMap (ofMulAction A G (G ⧸ (U : Subgroup G))) (compactlySupportedRep A G G A) :=
  (compactlySupportedRep A G G A).cosetLift U (convIndicator A U hU 1)
    (le_stabilizer_convIndicator_one U hU)

/-- The value of the image of `x ∈ A[G ⧸ U]` at `y` is the coefficient of `x` at `y U`. -/
private theorem cosetIndicator_apply (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (x : MonoidAlgebra A (G ⧸ (U : Subgroup G))) (y : G) :
    (cosetIndicator U hU x : LocallyConstant G A) y = x.coeff (y : G ⧸ (U : Subgroup G)) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | single q c =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [cosetIndicator, cosetLift_single, ← convIndicator_single_mul, mul_one,
      convIndicator_apply]
    simp [Finsupp.mapDomain_single]

private theorem cosetIndicator_injective (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    Function.Injective (cosetIndicator (A := A) U hU) := by
  intro x x' h
  ext q
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  rw [← cosetIndicator_apply U hU, ← cosetIndicator_apply U hU, h]

end TopologicalGroup

/-! ### Faithfulness -/

section Faithful

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]

/-- **Central convolution is faithful** on a locally profinite group: an element of the smooth
centre is determined by its action on the test functions. -/
theorem convolution_injective : Function.Injective (convolution (A := A) (G := G)) := by
  intro z z' h
  refine ext_of_ofMulAction_quotient_isCompact fun U hU ↦ ObjectProperty.hom_ext _ <|
    Rep.hom_ext <| IntertwiningMap.ext <| LinearMap.ext fun x ↦ cosetIndicator_injective U hU ?_
  have hz (y : SmoothCenter.{max u v} A G) := naturality_apply y
    (V := SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G))))
    (W := SmoothRep.of (compactlySupportedRep A G G A))
    (ObjectProperty.homMk (Rep.ofHom (cosetIndicator U hU))) x
  simp only [ObjectProperty.homMk_hom, Rep.hom_ofHom] at hz
  simp only [IntertwiningMap.toLinearMap_apply]
  rw [← hz, ← hz, ← convolution_apply, ← convolution_apply, h]

/-- **The distribution realization is faithful** on a locally profinite group: an element of the
smooth centre is determined by its distribution. -/
theorem toDistribution_injective : Function.Injective (toDistribution (A := A) (G := G)) := by
  intro z z' h
  refine convolution_injective <| LinearMap.ext fun f ↦ compactlySupported.ext fun x ↦ ?_
  have hk (g : G) : (compactlySupported.congrLeftₗ A A (Homeomorph.inv G)
      (compactlySupportedRep A Gᵐᵒᵖ G A (op x⁻¹) f) : LocallyConstant G A) g =
      (f : LocallyConstant G A) (g⁻¹ * x) := by
    simp [smul_eq_mul_unop]
  rw [convolution_apply_eq_toDistribution z f x hk, convolution_apply_eq_toDistribution z' f x hk,
    h]

end Faithful

end TauCeti.SmoothCenter
