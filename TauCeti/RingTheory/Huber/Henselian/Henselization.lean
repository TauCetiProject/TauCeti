/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.RingTheory.Henselization.Henselian
public import TauCeti.RingTheory.Henselization.IndEtale
public import TauCeti.RingTheory.Henselization.Lift
public import TauCeti.RingTheory.Huber.Adic
public import TauCeti.RingTheory.Huber.Henselian.Independence
public import TauCeti.RingTheory.Huber.TensorProduct.Topology
import TauCeti.RingTheory.Henselian.CommonIdeal
import TauCeti.RingTheory.Henselian.Radical
import TauCeti.RingTheory.Henselization.Quotient
import TauCeti.RingTheory.Huber.TensorProduct.UniversalProperty
import TauCeti.RingTheory.IntegralOrder.LeftOrder

/-!
# The henselization of a Huber ring

Let `A` be a Huber ring with a pair of definition `P = (A₀, I)`, and let `(A₀ʰ, I A₀ʰ)` be the
henselization of the pair `(A₀, I)` (`TauCeti.Henselization.algebra`). The *henselization* of `A`
along `P` is the ring

  `Aʰ = A ⊗[A₀] A₀ʰ`,

topologised so that the image of `A₀ʰ` is a ring of definition, with ideal of definition generated
by `I`. This is the tensor topology (`TauCeti.Huber.TensorDatum.topology`) of the pairs of
definition `(A₀, I)` of `A₀` with its `I`-adic topology, `(A₀, I)` of `A`, and `(A₀ʰ, I A₀ʰ)` of
`A₀ʰ` with its `I A₀ʰ`-adic topology.

Henselization makes a Huber ring henselian without changing it infinitesimally: `A₀ʰ` has the
same quotients `A₀ʰ / Iⁿ A₀ʰ ≅ A₀ / Iⁿ` as `A₀` (`TauCeti.Henselization.quotientPowEquiv`), but
unlike the completion it is an ind-étale, hence flat, `A₀`-algebra. It is the ring underlying
Huber's henselization of a Huber ring along a rational subset of its adic spectrum, which replaces
the completed rational localisation in the comparison of étale cohomology of adic spaces with
that of schemes.

## Main definitions

* `TauCeti.Huber.PairOfDefinition.Henselization P`: the henselization `Aʰ = A ⊗[A₀] A₀ʰ` of `A`
  along the pair of definition `P = (A₀, I)`, with its topology and its algebra structures over
  `A₀`, `A` and `A₀ʰ`. It is the pushout of `A ← A₀ → A₀ʰ`
  (`TauCeti.Huber.PairOfDefinition.Henselization.isPushout`).
* `TauCeti.Huber.PairOfDefinition.Henselization.pairOfDefinition P`: the pair of definition of
  `Aʰ` formed by the image of `A₀ʰ` and the ideal generated there by `I`.
* `TauCeti.Huber.PairOfDefinition.Henselization.ringOfDefinitionEquiv P`: the ring of definition
  of `Aʰ` is isomorphic to `A₀ʰ`, by an isomorphism carrying `I A₀ʰ` onto the ideal of definition.
* `TauCeti.Huber.PairOfDefinition.Henselization.lift P φ hφ`: the continuous map `Aʰ → B`
  extending a continuous map `φ : A → B` to a henselian Huber ring.
* `TauCeti.Huber.PairOfDefinition.Henselization.algEquiv P P'`: the henselizations along two
  pairs of definition are isomorphic `A`-algebras.

## Main results

* `TauCeti.Huber.PairOfDefinition.Henselization.isHuberRing`: `Aʰ` is a Huber ring.
* `TauCeti.Huber.PairOfDefinition.Henselization.isHenselian`: `Aʰ` is a henselian Huber ring.
* `TauCeti.Huber.PairOfDefinition.Henselization.exists_sub_algebraMap_mem_idealImage`: every
  point of the ring of definition `A₀ʰ` of `Aʰ` is congruent to a point of `A₀` modulo each power
  of the ideal of definition. So `A₀ʰ` lies in the closure of `A₀`, by
  `TauCeti.Huber.PairOfDefinition.Henselization.pairOfDefinition_ringOfDefinition_subset_closure`.
* `TauCeti.Huber.PairOfDefinition.Henselization.algebraMap_mem_idealImage_iff`: a point of `A₀`
  maps into `Iⁿ A₀ʰ` exactly when it lies in `Iⁿ`. So the image of `Iⁿ A₀ʰ` lies in the closure of
  the image of `Iⁿ`, by
  `TauCeti.Huber.PairOfDefinition.Henselization.pairOfDefinition_idealImage_subset_closure`.
* `TauCeti.Huber.PairOfDefinition.Henselization.isAdicHom_algebraMap`: the canonical map
  `A → Aʰ` is adic, in particular continuous.
* `TauCeti.Huber.PairOfDefinition.Henselization.isHomeomorph_algebraMap_iff`: the canonical map
  `A → Aʰ` is an isomorphism of topological rings if and only if `A` is henselian. In particular
  a complete Hausdorff Huber ring, or a discrete ring, is its own henselization.
* `TauCeti.Huber.PairOfDefinition.Henselization.existsUnique_continuous_ringHom`: the universal
  property. Every continuous map from `A` to a henselian Huber ring extends uniquely to a
  continuous map from `Aʰ`. Uniqueness is
  `TauCeti.Huber.PairOfDefinition.Henselization.ringHom_ext`. The lift of `A → Aʰ` is the
  identity (`TauCeti.Huber.PairOfDefinition.Henselization.lift_self`), and lifts commute with
  post-composition by continuous maps (`TauCeti.Huber.PairOfDefinition.Henselization.comp_lift`).
* `TauCeti.Huber.PairOfDefinition.Henselization.isHomeomorph_algEquiv`: hence, up to a unique
  isomorphism of topological `A`-algebras, `Aʰ` does not depend on the pair of definition.

## Implementation notes

A continuous map `φ : A → B` to a henselian Huber ring need not map `A₀` into a bounded subring
of `B`, so `A₀ʰ → B` cannot be obtained by mapping the pair `(A₀, I)` into a henselian datum of
`B`. Instead, for a pair of definition `(B₀, J)` of `B` and `m` with `φ(Iᵐ) ⊆ J`, the subring of
`B` which stabilises the `B₀`-span `Z` of `φ(Iᵐ) φ(Iᵐ)` contains `φ(A₀)`, and is henselian along
`Z`, because `Z ⊆ J` is also an ideal of `B₀`. Its radical contains `φ(I)`, so the universal
property of the henselization of a pair applies. Uniqueness uses the same subring, built from
the two maps to be compared.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), §3.1, Lemma 3.1.3.
* B. Bhatt, *Lecture notes for a class on perfectoid spaces*, Lemma 7.2.5.
* [Stacks Project, Tag 0A02](https://stacks.math.columbia.edu/tag/0A02), the henselization of a
  pair.
-/

public section

open TensorProduct Topology Filter

universe u v

namespace TauCeti.Huber.PairOfDefinition

variable {A : Type u} [CommRing A] [TopologicalSpace A] (P : PairOfDefinition A)

/-- The **henselization** `Aʰ = A ⊗[A₀] A₀ʰ` of a Huber ring `A` along a pair of definition
`P = (A₀, I)`, where `A₀ʰ` is the henselization of the pair `(A₀, I)`. Its topology makes the
image of `A₀ʰ` a ring of definition, with ideal of definition generated by `I`
(`TauCeti.Huber.PairOfDefinition.Henselization.pairOfDefinition`). -/
@[expose] def Henselization : Type u :=
  A ⊗[P.ringOfDefinition] TauCeti.Henselization.algebra P.idealOfDefinition

namespace Henselization

/-- The henselization `A₀ʰ` of the pair of definition. -/
local notation "A₀ʰ" => TauCeti.Henselization.algebra P.idealOfDefinition

noncomputable instance : CommRing P.Henselization :=
  inferInstanceAs (CommRing (A ⊗[P.ringOfDefinition] A₀ʰ))

noncomputable instance : Algebra P.ringOfDefinition P.Henselization :=
  inferInstanceAs (Algebra P.ringOfDefinition (A ⊗[P.ringOfDefinition] A₀ʰ))

noncomputable instance : Algebra A P.Henselization :=
  inferInstanceAs (Algebra A (A ⊗[P.ringOfDefinition] A₀ʰ))

/-- `Aʰ` is an algebra over the henselization `A₀ʰ` of the pair of definition, through the
second factor of the tensor product. -/
noncomputable instance : Algebra A₀ʰ P.Henselization :=
  (Algebra.TensorProduct.rightAlgebra : Algebra A₀ʰ (A ⊗[P.ringOfDefinition] A₀ʰ))

instance : IsScalarTower P.ringOfDefinition A P.Henselization :=
  inferInstanceAs (IsScalarTower P.ringOfDefinition A (A ⊗[P.ringOfDefinition] A₀ʰ))

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
instance : IsScalarTower P.ringOfDefinition A₀ʰ P.Henselization :=
  inferInstanceAs (IsScalarTower P.ringOfDefinition A₀ʰ (A ⊗[P.ringOfDefinition] A₀ʰ))

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- **`Aʰ` is the pushout of `A ← A₀ → A₀ʰ`.** -/
instance isPushout : Algebra.IsPushout P.ringOfDefinition A A₀ʰ P.Henselization :=
  inferInstanceAs (Algebra.IsPushout P.ringOfDefinition A A₀ʰ (A ⊗[P.ringOfDefinition] A₀ʰ))

/-- The map `A → Aʰ` is `a ↦ a ⊗ 1`. This holds by `rfl`: the algebra structure of `Aʰ` over `A`
is that of the tensor product `A ⊗[A₀] A₀ʰ`. -/
private theorem algebraMap_apply (a : A) :
    algebraMap A P.Henselization a = (a ⊗ₜ 1 : A ⊗[P.ringOfDefinition] A₀ʰ) :=
  rfl

/-- The map `A₀ʰ → Aʰ` is `c ↦ 1 ⊗ c`. This holds by `rfl`: the algebra structure of `Aʰ` over
`A₀ʰ` is `Algebra.TensorProduct.rightAlgebra`. -/
private theorem algebraMap_henselization_apply (c : A₀ʰ) :
    algebraMap A₀ʰ P.Henselization c = (1 ⊗ₜ c : A ⊗[P.ringOfDefinition] A₀ʰ) :=
  rfl

/-- The two maps `A → Aʰ` and `A₀ʰ → Aʰ` agree on `A₀`. -/
theorem algebraMap_algebraMap (a : P.ringOfDefinition) :
    algebraMap A₀ʰ P.Henselization (algebraMap P.ringOfDefinition A₀ʰ a) =
      algebraMap A P.Henselization a := by
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply P.ringOfDefinition A,
    Algebra.algebraMap_ofSubsemiring_apply]

/-- **`A₀ʰ` embeds in `Aʰ`.** The henselization is flat over `A₀`, so tensoring the inclusion
`A₀ → A` with it stays injective. -/
theorem algebraMap_henselization_injective :
    Function.Injective (algebraMap A₀ʰ P.Henselization) :=
  Algebra.TensorProduct.includeRight_injective (A := A) (R := P.ringOfDefinition)
    Subtype.val_injective

/-! ### The tensor datum -/

/-- The adic topology on the henselization of a pair, along the extended ideal. -/
noncomputable local instance (R : Type u) [CommRing R] (I : Ideal R) :
    WithIdeal (TauCeti.Henselization.algebra I) :=
  ⟨TauCeti.Henselization.extended I⟩

/-- The henselization of a pair carries the adic topology of its extended ideal. This holds by
`rfl`: `IsAdic J` says that the topology is `J.adicTopology`, and the topology of the local
`WithIdeal` instance above is by definition the adic topology of `TauCeti.Henselization.extended I`.
-/
private theorem isAdic_extended (R : Type u) [CommRing R] (I : Ideal R) :
    IsAdic (TauCeti.Henselization.extended I) :=
  (rfl)

/-- The compatible pairs of definition `(A₀, I)` of `A₀` and of `A` and `(A₀ʰ, I A₀ʰ)` of `A₀ʰ`
defining the topology of `Aʰ`. -/
private noncomputable def datum : TensorDatum P.ringOfDefinition A A₀ʰ where
  base := adic P.idealOfDefinition P.isAdic_idealOfDefinition P.fg_idealOfDefinition
  left := P
  right := adic (TauCeti.Henselization.extended P.idealOfDefinition) (isAdic_extended _ _)
    (P.fg_idealOfDefinition.map _)
  algebraMap_mem_left a _ := a.property
  algebraMap_mem_right _ _ := by simp
  map_idealOfDefinition_left := by
    ext x
    rw [Ideal.mem_map_iff_of_surjective _ fun y ↦ ⟨⟨y, by simp⟩, rfl⟩]
    refine ⟨?_, fun hx ↦ ⟨⟨x, by simp⟩, (mem_adic_idealOfDefinition ..).mpr hx, rfl⟩⟩
    rintro ⟨z, hz, rfl⟩
    exact (mem_adic_idealOfDefinition ..).mp hz
  map_idealOfDefinition_right := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun z hz ↦ ?_) fun x hx ↦ ?_
    · exact (mem_adic_idealOfDefinition ..).mpr
        (Ideal.mem_map_of_mem _ ((mem_adic_idealOfDefinition ..).mp hz))
    -- An element `x` of `I A₀ʰ` is the image of `I` under `A₀ → A₀ʰ`.
    let s : A₀ʰ →+* (adic (TauCeti.Henselization.extended P.idealOfDefinition) (isAdic_extended _ _)
        (P.fg_idealOfDefinition.map _)).ringOfDefinition :=
      (RingHom.id A₀ʰ).codRestrict _ fun _ ↦ by simp
    have hle : TauCeti.Henselization.extended P.idealOfDefinition ≤ Ideal.comap s
        (Ideal.map ((algebraMap P.ringOfDefinition A₀ʰ).restrict _ _
          fun _ _ ↦ by simp) (adic P.idealOfDefinition P.isAdic_idealOfDefinition
            P.fg_idealOfDefinition).idealOfDefinition) :=
      Ideal.map_le_iff_le_comap.mpr fun i hi ↦
        Ideal.mem_map_of_mem _ (x := ⟨i, by simp⟩) ((mem_adic_idealOfDefinition ..).mpr hi)
    exact hle ((mem_adic_idealOfDefinition ..).mp hx)

private theorem datum_base_ringOfDefinition : (datum P).base.ringOfDefinition = ⊤ :=
  adic_ringOfDefinition ..

private theorem datum_right_ringOfDefinition : (datum P).right.ringOfDefinition = ⊤ :=
  adic_ringOfDefinition ..

/-! ### The topology -/

variable [IsTopologicalRing A]

/-- The topology of `Aʰ`: the tensor topology for the pairs of definition `(A₀, I)` of `A₀` and
`A` and `(A₀ʰ, I A₀ʰ)` of `A₀ʰ`. Its neighbourhoods of zero are the images of the powers of the
ideal generated by `I` in the image of `A₀ʰ`. -/
@[instance_reducible] noncomputable def topology : TopologicalSpace P.Henselization :=
  (datum P).topology

noncomputable instance : TopologicalSpace P.Henselization :=
  topology P

instance isTopologicalRing : IsTopologicalRing P.Henselization :=
  (datum P).isTopologicalRing

/-- The pair of definition of `Aʰ`: the image of `A₀ʰ`, with the ideal generated by `I`
(`TauCeti.Huber.PairOfDefinition.Henselization.pairOfDefinition_ringOfDefinition`,
`TauCeti.Huber.PairOfDefinition.Henselization.map_ringOfDefinitionEquiv_extended`). -/
noncomputable def pairOfDefinition : PairOfDefinition P.Henselization :=
  (datum P).pairOfDefinition

private theorem pairOfDefinition_ringOfDefinition_eq_datum :
    (pairOfDefinition P).ringOfDefinition = (datum P).ringOfDefinition :=
  (datum P).pairOfDefinition_ringOfDefinition

/-- **`Aʰ` is a Huber ring.** -/
instance isHuberRing : IsHuberRing P.Henselization :=
  ⟨⟨pairOfDefinition P⟩⟩

/-- **The canonical map `A → Aʰ` is adic.** -/
instance isAdicHom_algebraMap : IsAdicHom (algebraMap A P.Henselization) :=
  (datum P).isAdicHom_includeLeft

/-- The canonical map `A → Aʰ` is continuous. -/
theorem continuous_algebraMap : Continuous (algebraMap A P.Henselization) :=
  (isAdicHom_algebraMap P).continuous

/-- The map `A₀ʰ → Aʰ` is continuous for the `I A₀ʰ`-adic topology on `A₀ʰ`. -/
private theorem continuous_algebraMap_henselization :
    Continuous (algebraMap A₀ʰ P.Henselization) :=
  have h : IsAdicHom (algebraMap A₀ʰ P.Henselization) := (datum P).isAdicHom_includeRight
  h.continuous

/-! ### The ring of definition -/

/-- The ring of definition of `Aʰ` is the image of `A₀ʰ`. -/
theorem pairOfDefinition_ringOfDefinition :
    (pairOfDefinition P).ringOfDefinition = (algebraMap A₀ʰ P.Henselization).range := by
  rw [pairOfDefinition_ringOfDefinition_eq_datum]
  refine le_antisymm ((datum P).ringOfDefinition_le_iff.mpr fun b hb c _ ↦ ?_) ?_
  · -- `b ⊗ c = (b ⊗ 1) (1 ⊗ c)` is the image of `b c ∈ A₀ʰ`.
    refine RingHom.mem_range.mpr ⟨algebraMap P.ringOfDefinition A₀ʰ ⟨b, hb⟩ * c, ?_⟩
    have h : algebraMap A₀ʰ P.Henselization (algebraMap P.ringOfDefinition A₀ʰ ⟨b, hb⟩ * c) =
        algebraMap A P.Henselization b * algebraMap A₀ʰ P.Henselization c := by
      rw [map_mul, algebraMap_algebraMap]
    rw [algebraMap_apply, algebraMap_henselization_apply] at h
    exact h.trans ((Algebra.TensorProduct.tmul_mul_tmul b 1 1 c).trans (by rw [mul_one, one_mul]))
  · rintro _ ⟨c, rfl⟩
    exact (datum P).one_tmul_mem_ringOfDefinition (by
      rw [datum_right_ringOfDefinition]; exact Subring.mem_top c)

/-- **The ring of definition of `Aʰ` is the henselization of `(A₀, I)`.** The map `A₀ʰ → Aʰ` is an
isomorphism onto the ring of definition of `Aʰ`. -/
noncomputable def ringOfDefinitionEquiv : A₀ʰ ≃+* (pairOfDefinition P).ringOfDefinition :=
  RingEquiv.ofBijective
    ((algebraMap A₀ʰ P.Henselization).codRestrict _ fun x ↦
      (pairOfDefinition_ringOfDefinition P).ge (RingHom.mem_range_self _ x))
    ⟨fun _ _ h ↦ algebraMap_henselization_injective P (congrArg Subtype.val h), fun y ↦ by
      obtain ⟨x, hx⟩ := (pairOfDefinition_ringOfDefinition P).le y.property
      exact ⟨x, Subtype.ext hx⟩⟩

@[simp]
theorem coe_ringOfDefinitionEquiv_apply (x : A₀ʰ) :
    (ringOfDefinitionEquiv P x : P.Henselization) = algebraMap A₀ʰ P.Henselization x :=
  (rfl)

/-- The isomorphism `A₀ʰ ≃ A₀'` onto the ring of definition `A₀'` of `Aʰ` carries the extended
ideal `I A₀ʰ` onto the ideal of definition of `Aʰ`. -/
theorem map_ringOfDefinitionEquiv_extended :
    (TauCeti.Henselization.extended P.idealOfDefinition).map (ringOfDefinitionEquiv P) =
      (pairOfDefinition P).idealOfDefinition := by
  -- Compare with the ideal of definition `J` of the tensor datum, the image of `I`.
  let c : (datum P).ringOfDefinition →+* (pairOfDefinition P).ringOfDefinition :=
    (datum P).ringOfDefinition.subtype.codRestrict _ fun y ↦ by
      rw [pairOfDefinition_ringOfDefinition_eq_datum]
      exact y.property
  -- On `A₀`, the isomorphism is the structure map of the tensor datum.
  have key (d : P.ringOfDefinition) (hd : d ∈ (datum P).base.ringOfDefinition) :
      c ((datum P).toRingOfDefinition ⟨d, hd⟩) =
        ringOfDefinitionEquiv P (algebraMap P.ringOfDefinition A₀ʰ d) := by
    refine Subtype.ext ?_
    rw [coe_ringOfDefinitionEquiv_apply, ← IsScalarTower.algebraMap_apply]
    exact (datum P).coe_toRingOfDefinition _
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr <| Ideal.map_le_iff_le_comap.mpr fun i hi ↦ ?_)
    fun x hx ↦ ?_
  · -- `I` maps into `J`.
    have hi' : i ∈ (datum P).base.ringOfDefinition := by
      rw [datum_base_ringOfDefinition]
      exact Subring.mem_top i
    have hz : (⟨i, hi'⟩ : (datum P).base.ringOfDefinition) ∈ (datum P).base.idealOfDefinition :=
      (mem_adic_idealOfDefinition ..).mpr hi
    simp only [Ideal.mem_comap, RingHom.coe_coe]
    rw [← key i hi']
    refine (datum P).mem_pairOfDefinition_idealOfDefinition.mpr ?_
    rw [TensorDatum.idealOfDefinition_def]
    exact Ideal.mem_map_of_mem _ hz
  · -- `J` is generated by the image of `I`.
    have hle : (datum P).idealOfDefinition ≤ Ideal.comap c (Ideal.map (ringOfDefinitionEquiv P)
        (TauCeti.Henselization.extended P.idealOfDefinition)) := by
      rw [TensorDatum.idealOfDefinition_def]
      refine Ideal.map_le_iff_le_comap.mpr fun ⟨z, hz'⟩ hz ↦ ?_
      simp only [Ideal.mem_comap]
      rw [key z hz']
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ((mem_adic_idealOfDefinition ..).mp hz))
    exact Ideal.mem_comap.mp (hle ((datum P).mem_pairOfDefinition_idealOfDefinition.mp hx))

/-- A point `x` of `A₀ʰ` lies in `Iⁿ A₀ʰ` exactly when its image in the ring of definition of `Aʰ`
lies in the `n`-th power of the ideal of definition of `Aʰ`. -/
private theorem ringOfDefinitionEquiv_mem_pow_iff (x : A₀ʰ) (n : ℕ) :
    ringOfDefinitionEquiv P x ∈ (pairOfDefinition P).idealOfDefinition ^ n ↔
      x ∈ TauCeti.Henselization.extended P.idealOfDefinition ^ n := by
  rw [← map_ringOfDefinitionEquiv_extended, ← Ideal.map_pow, Ideal.apply_mem_of_equiv_iff]

/-- **The image of `A₀` is dense in the ring of definition of `Aʰ`**, in the following algebraic
form: every point of the ring of definition `A₀ʰ` of `Aʰ` is congruent to the image of a point of
`A₀` modulo each power of the ideal of definition `I A₀ʰ`. This is the surjectivity of
`A₀ / Iⁿ → A₀ʰ / Iⁿ A₀ʰ` (`TauCeti.Henselization.quotient_pow_bijective`). -/
theorem exists_sub_algebraMap_mem_idealImage {x : P.Henselization}
    (hx : x ∈ (pairOfDefinition P).ringOfDefinition) (n : ℕ) :
    ∃ a ∈ P.ringOfDefinition,
      x - algebraMap A P.Henselization a ∈ (pairOfDefinition P).idealImage n := by
  obtain ⟨c, rfl⟩ := (pairOfDefinition_ringOfDefinition P).le hx
  obtain ⟨a, ha⟩ := TauCeti.Henselization.exists_sub_algebraMap_mem_map_of_reducedMap_surjective _
    (TauCeti.Henselization.quotient_pow_bijective P.idealOfDefinition n).surjective c
  rw [Ideal.map_pow] at ha
  refine ⟨a, a.property, (mem_idealImage _ n).mpr ⟨ringOfDefinitionEquiv P
    (c - algebraMap P.ringOfDefinition _ a), (ringOfDefinitionEquiv_mem_pow_iff P _ n).mpr ha, ?_⟩⟩
  simp [algebraMap_algebraMap]

/-- A point of `A₀` maps into the image of the `n`-th power of the ideal of definition of `Aʰ`
exactly when it lies in `Iⁿ`. This is the injectivity of `A₀ / Iⁿ → A₀ʰ / Iⁿ A₀ʰ`
(`TauCeti.Henselization.quotient_pow_bijective`). -/
theorem algebraMap_mem_idealImage_iff (a : P.ringOfDefinition) (n : ℕ) :
    algebraMap A P.Henselization a ∈ (pairOfDefinition P).idealImage n ↔
      a ∈ P.idealOfDefinition ^ n := by
  rw [← algebraMap_algebraMap, ← coe_ringOfDefinitionEquiv_apply, mem_idealImage]
  simp only [Subtype.coe_inj, exists_eq_right, ringOfDefinitionEquiv_mem_pow_iff,
    TauCeti.Henselization.extended, ← Ideal.map_pow]
  exact ⟨TauCeti.Henselization.mem_of_algebraMap_mem_map_of_reducedMap_injective
    _ (TauCeti.Henselization.quotient_pow_bijective _ n).injective, Ideal.mem_map_of_mem _⟩

/-- The image of the `n`-th power of the ideal of definition of `Aʰ` lies in the closure of the
image of `Iⁿ`. -/
theorem pairOfDefinition_idealImage_subset_closure (n : ℕ) :
    ((pairOfDefinition P).idealImage n : Set P.Henselization) ⊆
      closure (algebraMap A P.Henselization '' P.idealImage n) := by
  intro x hx
  refine (mem_closure_iff_nhds_basis
    ((pairOfDefinition P).hasBasis_nhds_zero.nhds_of_zero x)).mpr fun m _ ↦ ?_
  obtain ⟨a, ha, hxa⟩ := exists_sub_algebraMap_mem_idealImage P
    ((pairOfDefinition P).idealImage_le_ringOfDefinition n hx) (max m n)
  refine ⟨algebraMap A P.Henselization a, ⟨a, ?_, rfl⟩,
    sub_mem_comm_iff.mp ((pairOfDefinition P).idealImage_anti (le_max_left m n) hxa)⟩
  -- `ι a = x - (x - ι a)` lies in the image of `Iⁿ A₀ʰ`, so `a ∈ Iⁿ`.
  have h := sub_mem hx ((pairOfDefinition P).idealImage_anti (le_max_right m n) hxa)
  rw [sub_sub_cancel] at h
  exact (P.mem_idealImage n).mpr ⟨⟨a, ha⟩, (algebraMap_mem_idealImage_iff P ⟨a, ha⟩ n).mp h, rfl⟩

/-- The ring of definition `A₀ʰ` of `Aʰ` lies in the closure of the image of `A₀`. This is
`TauCeti.Huber.PairOfDefinition.Henselization.pairOfDefinition_idealImage_subset_closure` for
`n = 0`. -/
theorem pairOfDefinition_ringOfDefinition_subset_closure :
    ((pairOfDefinition P).ringOfDefinition : Set P.Henselization) ⊆
      closure (algebraMap A P.Henselization '' P.ringOfDefinition) := by
  simpa using pairOfDefinition_idealImage_subset_closure P 0

/-! ### Henselianity -/

/-- **The henselization of a Huber ring is henselian.** Its ring of definition is the
henselization of `(A₀, I)`, which is henselian along `I A₀ʰ`. -/
instance isHenselian : IsHenselian P.Henselization := by
  refine (pairOfDefinition P).henselianRing_iff_isHenselian.mp ?_
  refine (ringOfDefinitionEquiv P : A₀ʰ →+* _).henselianRing_of_surjOn
    (I := TauCeti.Henselization.extended P.idealOfDefinition) fun y hy ↦ ?_
  rw [← map_ringOfDefinitionEquiv_extended] at hy
  exact (Ideal.mem_map_of_equiv _ y).mp hy

/-! ### Henselian rings are their own henselizations -/

section IsHenselian

variable [IsHuberRing A] [IsHenselian A]

/-- If `A` is henselian, then so is `(A₀, I)`, so `A₀ʰ = A₀` and `Aʰ = A ⊗[A₀] A₀ = A`. -/
private noncomputable def algEquivOfIsHenselian : P.Henselization ≃ₐ[A] A :=
  haveI := P.henselianRing_iff_isHenselian.mpr ‹_›
  (Algebra.TensorProduct.congr AlgEquiv.refl
    (TauCeti.Henselization.algEquivOfHenselianRing P.idealOfDefinition)).trans
      (Algebra.TensorProduct.rid P.ringOfDefinition A A)

/-- If `A` is henselian, the inverse of `A → Aʰ` maps the ring of definition of `Aʰ` into `A₀`. -/
private theorem algEquivOfIsHenselian_mem_ringOfDefinition {y : P.Henselization}
    (hy : y ∈ (pairOfDefinition P).ringOfDefinition) :
    algEquivOfIsHenselian P y ∈ P.ringOfDefinition := by
  have := P.henselianRing_iff_isHenselian.mpr ‹_›
  obtain ⟨x, rfl⟩ := (pairOfDefinition_ringOfDefinition P).le hy
  obtain ⟨d, rfl⟩ :=
    (TauCeti.Henselization.bijective_algebraMap_of_henselianRing P.idealOfDefinition).2 x
  rw [algebraMap_algebraMap, AlgEquiv.commutes]
  exact d.property

/-- If `A` is henselian, the inverse of `A → Aʰ` is continuous: it carries the `n`-th basic
neighbourhood of zero of `Aʰ`, generated by `Iⁿ`, into `Iⁿ`. -/
private theorem continuous_algEquivOfIsHenselian : Continuous (algEquivOfIsHenselian P) := by
  -- The inverse restricts to a map `A₀' → A₀` on the rings of definition.
  let g : (pairOfDefinition P).ringOfDefinition →+* P.ringOfDefinition :=
    (((algEquivOfIsHenselian P : P.Henselization →ₐ[A] A) : P.Henselization →+* A).comp
      (pairOfDefinition P).ringOfDefinition.subtype).codRestrict _ fun y ↦
        algEquivOfIsHenselian_mem_ringOfDefinition P y.property
  have hg (d : P.ringOfDefinition) :
      g (ringOfDefinitionEquiv P (algebraMap P.ringOfDefinition A₀ʰ d)) = d :=
    Subtype.ext ((congrArg (algEquivOfIsHenselian P) (algebraMap_algebraMap P d)).trans
      (AlgEquiv.commutes _ _))
  -- `g` carries the ideal of definition `Jⁿ = (I A₀ʰ)ⁿ` of `Aʰ` into `Iⁿ`.
  have hJ (n : ℕ) : (pairOfDefinition P).idealOfDefinition ^ n ≤
      (P.idealOfDefinition ^ n).comap g := by
    rw [← map_ringOfDefinitionEquiv_extended, ← Ideal.map_pow, ← Ideal.map_pow, Ideal.map_map,
      Ideal.map_le_iff_le_comap]
    intro d hd
    simpa only [Ideal.mem_comap, RingHom.comp_apply, RingHom.coe_coe, hg] using hd
  refine continuous_of_tendsto_nhds_zero (algEquivOfIsHenselian P)
    (((pairOfDefinition P).hasBasis_nhds_zero.tendsto_iff P.hasBasis_nhds_zero).mpr
      fun n _ ↦ ⟨n, trivial, fun x hx ↦ ?_⟩)
  obtain ⟨y, hy, rfl⟩ := ((pairOfDefinition P).mem_idealImage n).mp hx
  exact (P.mem_idealImage n).mpr ⟨g y, hJ n hy, rfl⟩

end IsHenselian

/-- **A Huber ring is its own henselization exactly when it is henselian.** The canonical map
`A → Aʰ` is an isomorphism of topological rings if and only if `A` is henselian. In particular,
complete Hausdorff and discrete Huber rings are their own henselizations. -/
theorem isHomeomorph_algebraMap_iff [IsHuberRing A] :
    IsHomeomorph (algebraMap A P.Henselization) ↔ IsHenselian A := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · -- Transport henselianity back from `Aʰ`.
    obtain ⟨-, g, -, hgr, hg⟩ := isHomeomorph_iff_exists_inverse.mp h
    let e := RingEquiv.ofBijective (algebraMap A P.Henselization) h.bijective
    have he : ⇑e.symm = g := funext fun x ↦ e.symm_apply_eq.mpr (hgr x).symm
    exact IsHenselian.of_ringEquiv e.symm (he ▸ hg) (continuous_algebraMap P)
  · have hl (a : A) : algEquivOfIsHenselian P (algebraMap A P.Henselization a) = a :=
      AlgEquiv.commutes _ a
    exact isHomeomorph_iff_exists_inverse.mpr ⟨continuous_algebraMap P, _, hl,
      fun x ↦ (algEquivOfIsHenselian P).injective (hl _), continuous_algEquivOfIsHenselian P⟩

/-! ### The universal property -/

section Lift

variable {B : Type v} [CommRing B]

/-! #### Henselian subrings cut out by a small submodule -/

/-- The `B₀`-span of the products `f₁ x * f₂ y` with `x, y ∈ K`. -/
private def productSpan (B₀ : Subring B) {C : Type*} [CommRing C] (f₁ f₂ : C →+* B)
    (K : Ideal C) : Submodule B₀ B :=
  Submodule.span B₀ (Set.image2 (fun x y ↦ f₁ x * f₂ y) K K)

section ProductSpan

variable {B₀ : Subring B} {C : Type*} [CommRing C] {f₁ f₂ : C →+* B} {K : Ideal C}

private theorem mul_mem_productSpan {x y : C} (hx : x ∈ K) (hy : y ∈ K) :
    f₁ x * f₂ y ∈ productSpan B₀ f₁ f₂ K :=
  Submodule.subset_span (Set.mem_image2_of_mem hx hy)

private theorem left_mem_leftOrder (c : C) :
    f₁ c ∈ (productSpan B₀ f₁ f₂ K).leftOrder :=
  Submodule.mem_leftOrder_span_iff.mpr <| Set.forall_mem_image2.mpr fun x hx y hy ↦ by
    simpa [productSpan, mul_assoc] using
      mul_mem_productSpan (B₀ := B₀) (f₁ := f₁) (f₂ := f₂) (K.mul_mem_left c hx) hy

private theorem right_mem_leftOrder (c : C) :
    f₂ c ∈ (productSpan B₀ f₁ f₂ K).leftOrder :=
  Submodule.mem_leftOrder_span_iff.mpr <| Set.forall_mem_image2.mpr fun x hx y hy ↦ by
    simpa [productSpan, mul_left_comm] using
      mul_mem_productSpan (B₀ := B₀) (f₁ := f₁) (f₂ := f₂) hx (K.mul_mem_left c hy)

/-- If `f₁` and `f₂` map `K` into the ideal of definition `J` of a pair of definition `Q`, then
`productSpan` lies in `J`. -/
private theorem mem_idealImage_of_mem_productSpan [TopologicalSpace B] (Q : PairOfDefinition B)
    {f₁ f₂ : C →+* B} (h₁ : ∀ x ∈ K, f₁ x ∈ Q.idealImage 1) (h₂ : ∀ x ∈ K, f₂ x ∈ Q.idealImage 1)
    {z : B} (hz : z ∈ productSpan Q.ringOfDefinition f₁ f₂ K) : z ∈ Q.idealImage 1 := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    exact Q.idealImage_anti (by norm_num) (Q.mul_mem_idealImage_add (h₁ x hx) (h₂ y hy))
  | zero => exact zero_mem _
  | add z w _ _ hz hw => exact add_mem hz hw
  | smul c z _ hz => simpa [Subring.smul_def] using Q.mul_mem_idealImage c.property hz

/-- If `f₁` and `f₂` map `K` into the ideal of definition `J` of a pair of definition `(B₀, J)`
along which `B₀` is henselian, then the left order of `Z = productSpan B₀ f₁ f₂ K` is henselian
along `Z`: the ideal `Z` of the left order is also an ideal of `B₀` contained in `J`. -/
private theorem henselianRing_leftOrderIdeal [TopologicalSpace B] (Q : PairOfDefinition B)
    [HenselianRing Q.ringOfDefinition Q.idealOfDefinition] {f₁ f₂ : C →+* B}
    (h₁ : ∀ x ∈ K, f₁ x ∈ Q.idealImage 1) (h₂ : ∀ x ∈ K, f₂ x ∈ Q.idealImage 1) :
    HenselianRing (productSpan Q.ringOfDefinition f₁ f₂ K).leftOrder
      (productSpan Q.ringOfDefinition f₁ f₂ K).leftOrderIdeal :=
  RingHom.henselianRing_of_surjOn (I := Q.idealOfDefinition)
    (algebraMap Q.ringOfDefinition (productSpan Q.ringOfDefinition f₁ f₂ K).leftOrder)
    fun t ht ↦ by
      obtain ⟨j, hj, hjt⟩ := (Q.mem_idealImage 1).mp
        (mem_idealImage_of_mem_productSpan Q h₁ h₂ (Submodule.mem_leftOrderIdeal.mp ht))
      exact ⟨j, by simpa using hj, Subtype.ext hjt⟩

end ProductSpan

/-- If `f` maps `L` into the `k`-th neighbourhood `Jᵏ` of zero of `B`, then so does the ideal of
the left order of `productSpan B₀ f f K` generated by `f (K K L)`: its generators `t f(a z)` with
`a ∈ K K` and `z ∈ L` are `(t f(a)) f(z)` with `t f(a) ∈ productSpan B₀ f f K ⊆ B₀`. -/
private theorem mem_idealImage_of_mem_map [TopologicalSpace B] (Q : PairOfDefinition B)
    {C : Type*} [CommRing C] {f : C →+* B} {K L : Ideal C} {k : ℕ}
    (hZ : ∀ z ∈ productSpan Q.ringOfDefinition f f K, z ∈ Q.ringOfDefinition)
    (hL : ∀ w ∈ L, f w ∈ Q.idealImage k)
    {t : (productSpan Q.ringOfDefinition f f K).leftOrder}
    (ht : t ∈ (K * K * L).map (f.codRestrict _ left_mem_leftOrder)) :
    (t : B) ∈ Q.idealImage k := by
  suffices ∀ s : (productSpan Q.ringOfDefinition f f K).leftOrder, ((s * t : _) : B) ∈
      Q.idealImage k by simpa using this 1
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨w, hw, rfl⟩ := ht
    intro s
    refine Submodule.mul_induction_on hw (fun a ha z hz ↦ ?_) fun x y hx hy ↦ ?_
    · have hfa : f a ∈ productSpan Q.ringOfDefinition f f K :=
        Submodule.mul_induction_on ha (fun x hx y hy ↦ by simpa using mul_mem_productSpan hx hy)
          fun x y hx hy ↦ by simpa using add_mem hx hy
      simpa [mul_assoc] using
        Q.mul_mem_idealImage (hZ _ (Submodule.mem_leftOrder_iff.mp s.property _ hfa)) (hL z hz)
    · simpa [mul_add] using add_mem hx hy
  | zero => simp
  | add t t' _ _ ht ht' => exact fun s ↦ by simpa [mul_add] using add_mem (ht s) (ht' s)
  | smul c t _ ht => exact fun s ↦ by simpa [mul_assoc] using ht (s * c)

variable [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B] [IsHenselian B]

omit [IsTopologicalRing A] in
/-- **The lift on `A₀ʰ`.** For a continuous map `φ : A → B` to a henselian Huber ring, the
restriction of `φ` to `A₀` extends to a map `A₀ʰ → B`, continuous for the `I A₀ʰ`-adic topology.
See the implementation notes in the module docstring. -/
private theorem exists_continuous_ringHom_henselization {φ : A →+* B} (hφ : Continuous φ) :
    ∃ g : A₀ʰ →+* B, g.comp (algebraMap P.ringOfDefinition A₀ʰ) =
      φ.comp P.ringOfDefinition.subtype ∧ Continuous g := by
  obtain ⟨Q⟩ := IsHuberRing.nonempty_pairOfDefinition (A := B)
  have := Q.henselianRing_iff_isHenselian.mpr ‹_›
  set f := φ.comp P.ringOfDefinition.subtype
  have hf : Continuous f := hφ.comp continuous_subtypeVal
  obtain ⟨m, hm⟩ := Q.exists_pow_mem_idealImage_of_continuous P.isAdic_idealOfDefinition hf 1
  set Z := productSpan Q.ringOfDefinition f f (P.idealOfDefinition ^ m)
  have := henselianRing_leftOrderIdeal Q hm hm
  let f₀ : P.ringOfDefinition →+* Z.leftOrder := f.codRestrict _ left_mem_leftOrder
  let _ : Algebra P.ringOfDefinition Z.leftOrder := f₀.toAlgebra
  -- `I` maps into the radical of `Z`, since `f(i)²ᵐ = f(iᵐ) f(iᵐ)`.
  have hI : P.idealOfDefinition.map (algebraMap _ Z.leftOrder) ≤
      Z.leftOrderIdeal.radical :=
    Ideal.map_le_iff_le_comap.mpr fun i hi ↦ ⟨m + m, by
      simpa [pow_add, f₀, RingHom.algebraMap_toAlgebra] using
        mul_mem_productSpan (B₀ := Q.ringOfDefinition) (f₁ := f) (f₂ := f)
          (Ideal.pow_mem_pow hi m) (Ideal.pow_mem_pow hi m)⟩
  let g₀ := TauCeti.Henselization.lift (J := Z.leftOrderIdeal.radical) hI
  refine ⟨Z.leftOrder.subtype.comp g₀.toRingHom, RingHom.ext fun c ↦ ?_, ?_⟩
  · exact congrArg Subtype.val (g₀.commutes c)
  -- Continuity: `g₀ ((I A₀ʰ)ᵐ⁺ᵐ⁺ʳ)` lies in the ideal of `T` generated by `f(Iᵐ⁺ᵐ⁺ʳ)`, whose
  -- elements `t f(w) = (t f(a)) f(z)` with `a ∈ Iᵐ Iᵐ`, `z ∈ Iʳ` lie in `Jᵏ` once `f(Iʳ) ⊆ Jᵏ`.
  refine continuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero]
  refine ((isAdic_extended _ P.idealOfDefinition).hasBasis_nhds_zero.tendsto_iff
    Q.hasBasis_nhds_zero).mpr fun k _ ↦ ?_
  obtain ⟨r, hr⟩ := Q.exists_pow_mem_idealImage_of_continuous P.isAdic_idealOfDefinition hf k
  refine ⟨m + m + r, trivial, fun y hy ↦ ?_⟩
  have hy' :
      g₀ y ∈ (P.idealOfDefinition ^ (m + m + r)).map (algebraMap _ Z.leftOrder) := by
    have := Ideal.mem_map_of_mem (g₀ : A₀ʰ →+* Z.leftOrder) hy
    rwa [Ideal.map_pow, TauCeti.Henselization.map_extended, ← Ideal.map_pow] at this
  rw [pow_add, pow_add] at hy'
  exact mem_idealImage_of_mem_map Q (fun z hz ↦ Q.idealImage_le_ringOfDefinition 1
    (mem_idealImage_of_mem_productSpan Q hm hm hz)) hr hy'

/-- **Uniqueness in the universal property of the henselization.** Two continuous maps from `Aʰ`
to a henselian Huber ring which agree on `A` are equal. -/
theorem ringHom_ext {ψ₁ ψ₂ : P.Henselization →+* B} (h₁ : Continuous ψ₁) (h₂ : Continuous ψ₂)
    (h : ψ₁.comp (algebraMap A P.Henselization) = ψ₂.comp (algebraMap A P.Henselization)) :
    ψ₁ = ψ₂ := by
  refine Algebra.TensorProduct.ringHom_ext (f := ψ₁) (g := ψ₂) h ?_
  obtain ⟨Q⟩ := IsHuberRing.nonempty_pairOfDefinition (A := B)
  have := Q.henselianRing_iff_isHenselian.mpr ‹_›
  set f₁ := ψ₁.comp (algebraMap A₀ʰ P.Henselization)
  set f₂ := ψ₂.comp (algebraMap A₀ʰ P.Henselization)
  have hc := continuous_algebraMap_henselization P
  obtain ⟨n₁, hn₁⟩ :=
    Q.exists_pow_mem_idealImage_of_continuous (isAdic_extended _ P.idealOfDefinition) (g := f₁)
      (h₁.comp hc) 1
  obtain ⟨n₂, hn₂⟩ :=
    Q.exists_pow_mem_idealImage_of_continuous (isAdic_extended _ P.idealOfDefinition) (g := f₂)
      (h₂.comp hc) 1
  set n := max n₁ n₂
  set Z :=
    productSpan Q.ringOfDefinition f₁ f₂ (TauCeti.Henselization.extended P.idealOfDefinition ^ n)
  have := henselianRing_leftOrderIdeal Q
    (fun x hx ↦ hn₁ x (Ideal.pow_le_pow_right (le_max_left _ _) hx))
    (fun x hx ↦ hn₂ x (Ideal.pow_le_pow_right (le_max_right _ _) hx))
  -- `f₁` and `f₂` agree on `A₀`.
  have hA₀ (a : P.ringOfDefinition) :
      f₁ (algebraMap P.ringOfDefinition A₀ʰ a) = f₂ (algebraMap P.ringOfDefinition A₀ʰ a) := by
    simpa [f₁, f₂, algebraMap_algebraMap] using RingHom.congr_fun h a
  let g₁ : A₀ʰ →+* Z.leftOrder := f₁.codRestrict _ left_mem_leftOrder
  let g₂ : A₀ʰ →+* Z.leftOrder := f₂.codRestrict _ right_mem_leftOrder
  -- The image of `I` lies in the radical of `Z`, since `f₁(i)²ⁿ = f₁(iⁿ) f₂(iⁿ)`.
  have hI : P.idealOfDefinition.map (g₁.comp (algebraMap _ A₀ʰ)) ≤
      Ring.jacobson Z.leftOrder := by
    refine le_trans (b := Z.leftOrderIdeal.radical) ?_ HenselianRing.jac
    refine Ideal.map_le_iff_le_comap.mpr fun i hi ↦ ⟨n + n, ?_⟩
    have hin : algebraMap P.ringOfDefinition A₀ʰ i ^ n ∈
        TauCeti.Henselization.extended P.idealOfDefinition ^ n :=
      Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ hi) n
    have := mul_mem_productSpan (B₀ := Q.ringOfDefinition) (f₁ := f₁) (f₂ := f₂) hin hin
    rw [map_pow, map_pow, ← hA₀, ← pow_add] at this
    simpa [g₁] using this
  have hg := TauCeti.Henselization.ringHom_ext_of_map_le_jacobson (g₁ := g₁) (g₂ := g₂)
    (RingHom.ext fun a ↦ Subtype.ext (hA₀ a)) hI
  exact RingHom.ext fun c ↦ congrArg Subtype.val (RingHom.congr_fun hg c)

/-- **The universal property of the henselization.** The continuous map `Aʰ → B` extending a
continuous map `φ : A → B` to a henselian Huber ring. It is the unique such map
(`TauCeti.Huber.PairOfDefinition.Henselization.existsUnique_continuous_ringHom`). -/
noncomputable def lift (φ : A →+* B) (hφ : Continuous φ) : P.Henselization →+* B :=
  letI : Algebra P.ringOfDefinition B := (φ.comp P.ringOfDefinition.subtype).toAlgebra
  (Algebra.pushoutDesc P.Henselization { φ with commutes' := fun _ ↦ rfl }
    { (exists_continuous_ringHom_henselization P hφ).choose with
      commutes' := fun a ↦
        RingHom.congr_fun (exists_continuous_ringHom_henselization P hφ).choose_spec.1 a }
    fun _ _ ↦ mul_comm _ _).toRingHom

variable {φ : A →+* B} (hφ : Continuous φ)

omit [IsTopologicalRing A] in
/-- `lift` extends `φ`. -/
@[simp]
theorem lift_algebraMap (a : A) : lift P φ hφ (algebraMap A P.Henselization a) = φ a := by
  let : Algebra P.ringOfDefinition B := (φ.comp P.ringOfDefinition.subtype).toAlgebra
  simp only [lift, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.pushoutDesc_left]
  -- `simp` and `rw` cannot use `AlgHom.coe_mk` here: the `CommSemiring` instance on `A₀` in the
  -- `AlgHom` and the one in the local `Algebra` instance agree only up to unfolding.
  exact congrFun (AlgHom.coe_mk ..) a

omit [IsTopologicalRing A] in
/-- `lift` extends `φ`. -/
@[simp]
theorem lift_comp_algebraMap : (lift P φ hφ).comp (algebraMap A P.Henselization) = φ :=
  RingHom.ext (lift_algebraMap P hφ)

omit [IsTopologicalRing A] in
/-- On `A₀ʰ`, `lift` is the extension of `φ` given by the henselization of `(A₀, I)`. -/
private theorem lift_comp_algebraMap_henselization :
    (lift P φ hφ).comp (algebraMap A₀ʰ P.Henselization) =
      (exists_continuous_ringHom_henselization P hφ).choose := by
  let : Algebra P.ringOfDefinition B := (φ.comp P.ringOfDefinition.subtype).toAlgebra
  ext c
  simp only [lift, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, Algebra.pushoutDesc_right, AlgHom.coe_mk]

/-- `lift` is continuous. -/
theorem continuous_lift : Continuous (lift P φ hφ) := by
  refine (datum P).continuous _ ?_ ?_
  · exact (lift_comp_algebraMap P hφ).symm ▸ hφ
  · exact (lift_comp_algebraMap_henselization P hφ).symm ▸
      (exists_continuous_ringHom_henselization P hφ).choose_spec.2

/-- Every continuous map `Aʰ → B` extending `φ` is `lift`. -/
theorem eq_lift {ψ : P.Henselization →+* B} (hψ : Continuous ψ)
    (h : ψ.comp (algebraMap A P.Henselization) = φ) : ψ = lift P φ hφ :=
  ringHom_ext P hψ (continuous_lift P hφ) (h.trans (lift_comp_algebraMap P hφ).symm)

/-- **The universal property of the henselization of a Huber ring.** Every continuous map
`φ : A → B` to a henselian Huber ring extends uniquely to a continuous map `Aʰ → B`. -/
theorem existsUnique_continuous_ringHom (hφ : Continuous φ) :
    ∃! ψ : P.Henselization →+* B, Continuous ψ ∧ ψ.comp (algebraMap A P.Henselization) = φ :=
  ⟨lift P φ hφ, ⟨continuous_lift P hφ, lift_comp_algebraMap P hφ⟩,
    fun _ ⟨hψ, h⟩ ↦ eq_lift P hφ hψ h⟩

/-- `lift` commutes with post-composition by a continuous map of henselian Huber rings. -/
theorem comp_lift {B' : Type*} [CommRing B'] [TopologicalSpace B'] [IsTopologicalRing B']
    [IsHuberRing B'] [IsHenselian B'] {g : B →+* B'} (hg : Continuous g) :
    g.comp (lift P φ hφ) = lift P (g.comp φ) (hg.comp hφ) :=
  eq_lift P (hg.comp hφ) (hg.comp (continuous_lift P hφ)) (by
    rw [RingHom.comp_assoc, lift_comp_algebraMap])

/-- The lift of `A → Aʰ` along `P` is the identity. -/
@[simp]
theorem lift_self :
    lift P (algebraMap A P.Henselization) (continuous_algebraMap P) = RingHom.id _ :=
  (eq_lift P (continuous_algebraMap P) continuous_id (RingHom.id_comp _)).symm

end Lift

/-! ### Independence of the pair of definition -/

section PairOfDefinition

variable (P' : PairOfDefinition A)

/-- **The henselization does not depend on the pair of definition.** The henselizations of `A`
along two pairs of definition `P` and `P'` are isomorphic `A`-algebras. The isomorphism is the
unique continuous map extending `A → A'ʰ` (`TauCeti.Huber.PairOfDefinition.Henselization.lift`),
and it is a homeomorphism
(`TauCeti.Huber.PairOfDefinition.Henselization.isHomeomorph_algEquiv`). -/
noncomputable def algEquiv : P.Henselization ≃ₐ[A] P'.Henselization :=
  AlgEquiv.ofCommutes (RingEquiv.ofRingHom
    (lift P (algebraMap A P'.Henselization) (continuous_algebraMap P'))
    (lift P' (algebraMap A P.Henselization) (continuous_algebraMap P))
    (by simp [comp_lift P' _ (continuous_lift P (continuous_algebraMap P'))])
    (by simp [comp_lift P _ (continuous_lift P' (continuous_algebraMap P))]))
    (lift_algebraMap P (continuous_algebraMap P'))

/-- The isomorphism between the henselizations along two pairs of definition is `lift`. -/
theorem coe_algEquiv :
    ⇑(algEquiv P P') = lift P (algebraMap A P'.Henselization) (continuous_algebraMap P') :=
  -- By definition: `AlgEquiv.ofCommutes` and `RingEquiv.ofRingHom` keep the underlying function.
  -- The other lemmas about `algEquiv` are derived from this one rather than by unfolding.
  (rfl)

/-- The isomorphism from `Aʰ` along `P` to itself is the identity. -/
@[simp]
theorem algEquiv_self : algEquiv P P = AlgEquiv.refl := by
  ext x
  simp [coe_algEquiv]

/-- The isomorphisms between the henselizations along pairs of definition are compatible with
composition. -/
@[simp]
theorem algEquiv_trans (P'' : PairOfDefinition A) :
    (algEquiv P P').trans (algEquiv P' P'') = algEquiv P P'' := by
  ext x
  simpa [coe_algEquiv] using RingHom.congr_fun
    (comp_lift P (continuous_algebraMap P') (continuous_lift P' (continuous_algebraMap P''))) x

/-- The inverse of the isomorphism from `Aʰ` along `P` to `Aʰ` along `P'` is the isomorphism
in the other direction. -/
@[simp]
theorem algEquiv_symm : (algEquiv P P').symm = algEquiv P' P :=
  AlgEquiv.ext fun x ↦ (algEquiv P P').symm_apply_eq.mpr <| by
    rw [← AlgEquiv.trans_apply, algEquiv_trans, algEquiv_self, AlgEquiv.coe_refl, id_eq]

/-- The isomorphism between the henselizations along two pairs of definition is a
homeomorphism. -/
theorem isHomeomorph_algEquiv : IsHomeomorph (algEquiv P P') := by
  refine isHomeomorph_iff_exists_inverse.mpr ⟨?_, (algEquiv P P').symm,
    (algEquiv P P').symm_apply_apply, (algEquiv P P').apply_symm_apply, ?_⟩
  · rw [coe_algEquiv]
    exact continuous_lift P (continuous_algebraMap P')
  · rw [algEquiv_symm, coe_algEquiv]
    exact continuous_lift P' (continuous_algebraMap P)

end PairOfDefinition

end Henselization

end TauCeti.Huber.PairOfDefinition
