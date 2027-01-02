/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Unramified.Finite
public import TauCeti.RepresentationTheory.GroupAlgebra.RelativeTrace

/-!
# Splitting through a trace from the trivial subgroup

Let `G` be a finite group and `V` a `k[G]`-module. If `φ : V → V` is a `k`-linear map whose sum
of conjugates `∑_g g⁻¹ φ(g ·)` is the identity of `V` (Higman's criterion for `H = 1`), then
every `k`-linear one-sided inverse `ψ` of a `k[G]`-linear map out of or onto `V` can be averaged
into a `k[G]`-linear one, by `ψ ↦ ∑_g g⁻¹ φ ψ(g ·)` or `ψ ↦ ∑_g g⁻¹ ψ φ(g ·)` as in Maschke's
theorem, with `φ` in place of `1 / |G|`. So if `V` is projective over `k` then it is projective
over `k[G]`. Conversely, the identity of a projective `k[G]`-module is such a sum of conjugates,
as it is on a free module through the projection to the coefficients at `1 ∈ G`. If `k` is a
formally unramified `F`-algebra of essentially finite type, an `F`-linear `φ` with this property
gives a `k`-linear one, `Algebra.FormallyUnramified.extendScalars k φ`.

The main source of such `φ` is multiplication by an element `a` of `k[G]` whose trace
`∑_{g ∈ G} g a g⁻¹ = Tr_1^G(a)` from the trivial subgroup acts as the identity on `V`. That
hypothesis passes to submodules, so over a field `k` every submodule of `V` has a complement and
`V` is semisimple.

## Main results

* `LinearMap.sumOfConjugates_restrictScalars_comp`,
  `LinearMap.sumOfConjugates_comp_restrictScalars`: the sum of conjugates commutes with
  composition by `k[G]`-linear maps.
* `LinearMap.trace_comp_sumOfConjugates`: the sum of conjugates is self-adjoint for the trace form.
* `TauCeti.exists_leftInverse_of_sumOfConjugates_eq_id`,
  `TauCeti.exists_rightInverse_of_sumOfConjugates_eq_id`: averaging one-sided inverses through
  a `k`-linear map whose sum of conjugates is the identity.
* `TauCeti.moduleProjective_of_sumOfConjugates_eq_id`: such a module, projective over `k`, is
  projective over `k[G]`.
* `TauCeti.exists_sumOfConjugates_eq_id_of_moduleProjective`,
  `TauCeti.moduleProjective_iff_exists_sumOfConjugates_eq_id`: the identity of a projective
  `k[G]`-module is a sum of conjugates, so for a module projective over `k` this characterizes
  projectivity over `k[G]` (Higman's criterion for `H = 1`).
* `TauCeti.sumOfConjugates_mapRange_single_one_eq_id`: the case of a free module.
* `TauCeti.sumOfConjugates_extendScalars_eq_id`: the sum-of-conjugates identity passes from
  `F`-linear to `k`-linear maps along a formally unramified `F`-algebra `k`.
* `TauCeti.sumOfConjugates_distribSMul_toLinearMap_apply`: the sum of conjugates of
  multiplication by `a` is multiplication by `∑_g g a g⁻¹`.
* `TauCeti.isSemisimpleModule_of_forall_sum_conjRepresentation_smul_eq_self`: over a field, a
  module on which a trace `∑_g g a g⁻¹` from `1` acts as the identity is semisimple.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Proposition 11.3.4, pp. 198–199.
-/

public section

namespace LinearMap

variable {k G : Type*} [CommRing k] [Group G] [Fintype G]
  {U V W : Type*} [AddCommGroup U] [Module k U] [Module (MonoidAlgebra k G) U]
  [IsScalarTower k (MonoidAlgebra k G) U] [AddCommGroup V] [Module k V]
  [Module (MonoidAlgebra k G) V] [IsScalarTower k (MonoidAlgebra k G) V] [AddCommGroup W]
  [Module k W] [Module (MonoidAlgebra k G) W] [IsScalarTower k (MonoidAlgebra k G) W]

/-- Composing with a `k[G]`-linear map on the left commutes with taking the sum of conjugates. -/
@[simp]
theorem sumOfConjugates_restrictScalars_comp (f : V →ₗ[MonoidAlgebra k G] U) (φ : W →ₗ[k] V) :
    (f.restrictScalars k ∘ₗ φ).sumOfConjugates G = f.restrictScalars k ∘ₗ φ.sumOfConjugates G :=
  LinearMap.ext fun w ↦ by simp [sumOfConjugates_apply, conjugate_apply, map_sum]

/-- Composing with a `k[G]`-linear map on the right commutes with taking the sum of conjugates. -/
@[simp]
theorem sumOfConjugates_comp_restrictScalars (φ : V →ₗ[k] U) (f : W →ₗ[MonoidAlgebra k G] V) :
    (φ ∘ₗ f.restrictScalars k).sumOfConjugates G = φ.sumOfConjugates G ∘ₗ f.restrictScalars k :=
  LinearMap.ext fun w ↦ by simp [sumOfConjugates_apply, conjugate_apply]

/-- The `k`-linear map underlying the `k[G]`-linear sum of conjugates of `φ` is the sum of
conjugates of `φ`. -/
@[simp]
theorem restrictScalars_sumOfConjugatesEquivariant (φ : W →ₗ[k] V) :
    (φ.sumOfConjugatesEquivariant G).restrictScalars k = φ.sumOfConjugates G :=
  LinearMap.ext fun w ↦ by simp [sumOfConjugatesEquivariant_apply, sumOfConjugates_apply]

/-- **The sum of conjugates is self-adjoint for the trace form** `(φ, ψ) ↦ tr (φ ∘ ψ)` on the
`k`-linear endomorphisms of a `k[G]`-module. -/
theorem trace_comp_sumOfConjugates (φ ψ : V →ₗ[k] V) :
    trace k V (φ ∘ₗ ψ.sumOfConjugates G) = trace k V (φ.sumOfConjugates G ∘ₗ ψ) := by
  simp only [sumOfConjugates, ← Module.End.mul_eq_comp, Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ ?_
  simp only [conjugate, Equiv.inv_apply, inv_inv]
  exact trace_mul_cycle' k (φ ∘ₗ MonoidAlgebra.GroupSMul.linearMap k V g⁻¹) ψ
    (MonoidAlgebra.GroupSMul.linearMap k V g)

end LinearMap

namespace TauCeti

open MonoidAlgebra

section Averaging

variable {k G : Type*} [CommRing k] [Group G] [Fintype G]
  {V W : Type*} [AddCommGroup V] [Module k V] [Module (MonoidAlgebra k G) V]
  [IsScalarTower k (MonoidAlgebra k G) V] [AddCommGroup W] [Module k W]
  [Module (MonoidAlgebra k G) W] [IsScalarTower k (MonoidAlgebra k G) W]
  {φ : V →ₗ[k] V}

/-- **Averaging a retraction.** If a `k`-linear `φ : V → V` has sum of conjugates
`∑_g g⁻¹ φ(g ·)` equal to the identity, then a `k[G]`-linear map `i : V → W` with a `k`-linear
left inverse has a `k[G]`-linear left inverse. -/
theorem exists_leftInverse_of_sumOfConjugates_eq_id (hφ : φ.sumOfConjugates G = LinearMap.id)
    (i : V →ₗ[MonoidAlgebra k G] W) (π : W →ₗ[k] V) (hπ : ∀ v, π (i v) = v) :
    ∃ r : W →ₗ[MonoidAlgebra k G] V, ∀ v, r (i v) = v := by
  refine ⟨(φ ∘ₗ π).sumOfConjugatesEquivariant G, fun v => ?_⟩
  conv_rhs => rw [← LinearMap.id_apply (R := k) v, ← hφ, LinearMap.sumOfConjugates_apply]
  rw [LinearMap.sumOfConjugatesEquivariant_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [LinearMap.conjugate_apply, LinearMap.conjugate_apply, LinearMap.comp_apply, ← i.map_smul,
    hπ]

/-- **Averaging a section.** If a `k`-linear `φ : V → V` has sum of conjugates
`∑_g g⁻¹ φ(g ·)` equal to the identity, then a `k[G]`-linear map `p : W → V` with a `k`-linear
right inverse has a `k[G]`-linear right inverse. -/
theorem exists_rightInverse_of_sumOfConjugates_eq_id (hφ : φ.sumOfConjugates G = LinearMap.id)
    (p : W →ₗ[MonoidAlgebra k G] V) (s : V →ₗ[k] W) (hs : ∀ v, p (s v) = v) :
    ∃ σ : V →ₗ[MonoidAlgebra k G] W, ∀ v, p (σ v) = v := by
  refine ⟨(s ∘ₗ φ).sumOfConjugatesEquivariant G, fun v => ?_⟩
  conv_rhs => rw [← LinearMap.id_apply (R := k) v, ← hφ, LinearMap.sumOfConjugates_apply]
  rw [LinearMap.sumOfConjugatesEquivariant_apply, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [LinearMap.conjugate_apply, LinearMap.conjugate_apply, LinearMap.comp_apply, p.map_smul, hs]

/-- **Higman's criterion, easy direction, for `H = 1`.** A `k[G]`-module that is projective over
`k`, with a `k`-linear endomorphism `φ` whose sum of conjugates `∑_g g⁻¹ φ(g ·)` is the identity,
is projective over `k[G]`. -/
theorem moduleProjective_of_sumOfConjugates_eq_id [Module.Projective k V]
    (hφ : φ.sumOfConjugates G = LinearMap.id) :
    Module.Projective (MonoidAlgebra k G) V := by
  let p := Finsupp.linearCombination (MonoidAlgebra k G) (id : V → V)
  have hp : Function.Surjective p := fun v => ⟨Finsupp.single v 1, by simp [p]⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (p.restrictScalars k) LinearMap.id hp
  obtain ⟨σ, hσ⟩ := exists_rightInverse_of_sumOfConjugates_eq_id hφ p s
    fun v => LinearMap.congr_fun hs v
  exact Module.Projective.of_split σ p (LinearMap.ext hσ)

/-- On the free `k[G]`-module `ι →₀ k[G]`, the identity is the sum of conjugates `∑_g g⁻¹ φ₀(g ·)`
of the coordinatewise projection `φ₀` to the coefficient at `1 ∈ G`, `a ↦ single 1 (a 1)`. -/
theorem sumOfConjugates_mapRange_single_one_eq_id (ι : Type*) :
    (Finsupp.mapRange.linearMap (MonoidAlgebra.lsingle (R := k) (1 : G) ∘ₗ
      FunLike.evalLinearMap k (G →₀ k) 1 ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) :
        (ι →₀ MonoidAlgebra k G) →ₗ[k] ι →₀ MonoidAlgebra k G).sumOfConjugates G =
      LinearMap.id := by
  classical
  refine Finsupp.lhom_ext' fun i ↦ MonoidAlgebra.lhom_ext' fun h ↦ LinearMap.ext_ring ?_
  simp +contextual [LinearMap.sumOfConjugates_apply, LinearMap.conjugate_apply, Finsupp.smul_single,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, @eq_comm G 1, mul_eq_one_iff_eq_inv,
    Fintype.sum_eq_single h⁻¹]

/-- **Higman's criterion for `H = 1`, projective modules.** The identity of a projective
`k[G]`-module `V` is the sum of conjugates `∑_g g⁻¹ φ(g ·)` of a `k`-linear endomorphism `φ`. -/
theorem exists_sumOfConjugates_eq_id_of_moduleProjective
    [Module.Projective (MonoidAlgebra k G) V] :
    ∃ φ : V →ₗ[k] V, φ.sumOfConjugates G = LinearMap.id := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ‹Module.Projective (MonoidAlgebra k G) V›
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : (V →₀ MonoidAlgebra k G) →ₗ[k] V →₀ MonoidAlgebra k G,
      φ₀.sumOfConjugates G = LinearMap.id :=
    ⟨_, sumOfConjugates_mapRange_single_one_eq_id V⟩
  let p := Finsupp.linearCombination (MonoidAlgebra k G) (id : V → V)
  have hps : p.restrictScalars k ∘ₗ s.restrictScalars k = LinearMap.id := by
    rw [← LinearMap.restrictScalars_comp, hs, LinearMap.restrictScalars_id]
  refine ⟨p.restrictScalars k ∘ₗ φ₀ ∘ₗ s.restrictScalars k, ?_⟩
  rw [LinearMap.sumOfConjugates_restrictScalars_comp,
    LinearMap.sumOfConjugates_comp_restrictScalars, hφ₀, LinearMap.id_comp, hps]

/-- **Higman's criterion for `H = 1`.** A `k[G]`-module that is projective over `k` is projective
over `k[G]` if and only if its identity is the sum of conjugates `∑_g g⁻¹ φ(g ·)` of some
`k`-linear endomorphism `φ`. -/
theorem moduleProjective_iff_exists_sumOfConjugates_eq_id [Module.Projective k V] :
    Module.Projective (MonoidAlgebra k G) V ↔
      ∃ φ : V →ₗ[k] V, φ.sumOfConjugates G = LinearMap.id :=
  ⟨fun _ ↦ exists_sumOfConjugates_eq_id_of_moduleProjective,
    fun ⟨_, hφ⟩ ↦ moduleProjective_of_sumOfConjugates_eq_id hφ⟩

/-- **Higman's criterion descends along an unramified extension.** Let `k` be a formally
unramified `F`-algebra of essentially finite type and `V` a `k[G]`-module. If an `F`-linear
`φ : V → V` has `∑_g g⁻¹ φ(g v) = v` for every `v`, then the `k`-linear map
`extendScalars k φ` has sum of conjugates the identity. -/
theorem sumOfConjugates_extendScalars_eq_id {F : Type*} [CommRing F] [Algebra F k]
    [Algebra.FormallyUnramified F k] [Algebra.EssFiniteType F k] [Module F V]
    [IsScalarTower F k V] {φ : V →ₗ[F] V}
    (hφ : ∀ v, ∑ g : G,
      MonoidAlgebra.single g⁻¹ (1 : k) • φ (MonoidAlgebra.single g (1 : k) • v) = v) :
    (Algebra.FormallyUnramified.extendScalars k φ).sumOfConjugates G = LinearMap.id := by
  have h : ∑ g : G, (GroupSMul.linearMap k V g⁻¹).restrictScalars F ∘ₗ φ ∘ₗ
      (GroupSMul.linearMap k V g).restrictScalars F = LinearMap.id :=
    LinearMap.ext fun v ↦ by simpa [LinearMap.sum_apply] using hφ v
  rw [← Algebra.FormallyUnramified.extendScalars_id F k V, ← h, map_sum]
  simp only [Algebra.FormallyUnramified.extendScalars_apply_comp_restrictScalars,
    Algebra.FormallyUnramified.extendScalars_apply_restrictScalars_comp]
  exact LinearMap.ext fun v ↦ by
    simp [LinearMap.sumOfConjugates_apply, LinearMap.conjugate_apply, LinearMap.sum_apply]

/-- The sum of the conjugates `∑_g g⁻¹ a (g ·)` of multiplication by `a ∈ k[G]` is multiplication
by the trace `∑_g g a g⁻¹` from the trivial subgroup. -/
theorem sumOfConjugates_distribSMul_toLinearMap_apply (a : MonoidAlgebra k G) (v : V) :
    (DistribSMul.toLinearMap k V a).sumOfConjugates G v =
      (∑ g : G, conjRepresentation k G g a) • v := by
  rw [LinearMap.sumOfConjugates_apply, sum_conjRepresentation_eq_sum_inv_mul_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [LinearMap.conjugate_apply, DistribSMul.toLinearMap_apply, of_apply, of_apply, mul_smul,
    mul_smul]

end Averaging

section Field

variable {k G : Type*} [Field k] [Group G] [Fintype G]
  {V : Type*} [AddCommGroup V] [Module k V] [Module (MonoidAlgebra k G) V]
  [IsScalarTower k (MonoidAlgebra k G) V] {a : MonoidAlgebra k G}

/-- Over a field `k`, a `k[G]`-module on which a trace `∑_g g a g⁻¹` from the trivial subgroup
acts as the identity is semisimple: every submodule has a complement.

Unlike `TauCeti.moduleProjective_of_sumOfConjugates_eq_id`, this is stated for multiplication by
an element `a` of `k[G]` rather than for an arbitrary `k`-linear `φ`, so that the hypothesis
passes to submodules. For a general `φ` it fails: `φ(x) = x(1) • 1` on `k[G]` has
`∑_g g⁻¹ φ(g ·) = id`, but `k[G]` is not semisimple when the characteristic of `k` divides
`|G|`. -/
theorem isSemisimpleModule_of_forall_sum_conjRepresentation_smul_eq_self
    (ha : ∀ v : V, (∑ g : G, conjRepresentation k G g a) • v = v) :
    IsSemisimpleModule (MonoidAlgebra k G) V where
  exists_isCompl N := by
    obtain ⟨π, hπ⟩ := (N.subtype.restrictScalars k).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    obtain ⟨r, hr⟩ := exists_leftInverse_of_sumOfConjugates_eq_id
      (LinearMap.ext fun v : N => by
        rw [sumOfConjugates_distribSMul_toLinearMap_apply, LinearMap.id_apply]
        exact Subtype.ext (ha v.val))
      N.subtype π fun v => LinearMap.congr_fun hπ v
    exact ⟨LinearMap.ker r, LinearMap.isCompl_of_proj hr⟩

end Field

end TauCeti
