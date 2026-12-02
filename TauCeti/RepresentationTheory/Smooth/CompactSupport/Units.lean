/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsOpenUnits
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.Topology.LocallyConstant.CompactSupport.Eval
public import TauCeti.Topology.LocallyConstant.CompactSupport.OpenClosed

/-!
# Extension by zero from the units of a topological monoid

Let `M` be a Hausdorff topological monoid whose units form an open subspace (`IsOpenUnits M`), for
instance a Hausdorff topological field, or more generally a group with zero with continuous
inversion. The group `Mˣ` acts by left translation on itself and by left multiplication on `M`, so
it acts on the test functions `C_c^∞(Mˣ, V)` and `C_c^∞(M, V)` by
`TauCeti.compactlySupportedRep`, with `(a • f)(x) = f(a⁻¹ x)`. Extension by zero
`C_c^∞(Mˣ, V) → C_c^∞(M, V)` (`TauCeti.extendByZeroUnits`) intertwines these two
representations; its image consists of the test functions vanishing off `Mˣ`. For a group with
zero, these are the test functions vanishing at `0`.

In Tate's thesis, for a local field `F`, this is the inclusion `C_c^∞(F^×) ⊂ S(F)` of the
test functions with compact support in `F^×` into the Schwartz–Bruhat space; restricting
distributions along it separates an eigendistribution into its part on `F^×` and its part
supported at `0`.

## Main definitions

* `TauCeti.extendByZeroUnits R M V`: extension by zero `C_c^∞(Mˣ, V) → C_c^∞(M, V)`, as an
  intertwining map of the translation representations of `Mˣ`.

## Main results

* `TauCeti.extendByZeroUnits_apply_val`, `TauCeti.extendByZeroUnits_apply_of_not_isUnit`: the
  extension agrees with the function on `Mˣ` and vanishes off it.
* `TauCeti.extendByZeroUnits_injective`: extension by zero is injective.
* `TauCeti.mem_range_extendByZeroUnits_iff`: a test function on `M` is an extension by zero
  exactly when it vanishes off `Mˣ`.
* `TauCeti.range_extendByZeroUnits`: for a group with zero `G₀`, the image of extension by zero is
  the kernel of evaluation at `0`.
* `TauCeti.dualAnnihilator_range_extendByZeroUnits`: for a group with zero `G₀`, the functionals on
  `C_c^∞(G₀, R)` vanishing on `C_c^∞(G₀ˣ, R)` are the multiples of evaluation at `0`.

## References

* S. S. Kudla, *Tate's thesis*, in J. Bernstein and S. Gelbart, eds., *An Introduction to the
  Langlands Program*, §3, (3.2).
* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.2, Proposition 2, p. 8.
-/

public section

noncomputable section

open Function Set Topology LocallyConstant

namespace TauCeti

variable (R M V : Type*) [Semiring R] [AddCommMonoid V] [Module R V] [Monoid M]
  [TopologicalSpace M] [IsOpenUnits M] [T2Space M]

omit [T2Space M] in
/-- The units of `M` form an open subset of `M`. -/
private theorem isOpen_range_unitsVal : IsOpen (range (Units.val : Mˣ → M)) :=
  IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range

/-- The units of `M`, as a subspace of `M`, are homeomorphic to `Mˣ`. -/
private def unitsHomeomorphRange : Mˣ ≃ₜ range (Units.val : Mˣ → M) :=
  IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding.toHomeomorph

/-- Extension by zero from the units, as a linear map: restriction along the homeomorphism of `Mˣ`
with the open subspace of units, followed by extension by zero from that subspace. -/
private def extendByZeroUnitsAux : compactlySupported R Mˣ V →ₗ[R] compactlySupported R M V :=
  compactlySupported.extendByZero R V (isOpen_range_unitsVal M) ∘ₗ
    (comapₗ R ((unitsHomeomorphRange M).symm : C(range (Units.val : Mˣ → M), Mˣ))).restrict
      fun _ hf => mem_compactlySupported.2 ((mem_compactlySupported.1 hf).comp_homeomorph _)

variable {R M V} in
private theorem extendByZeroUnitsAux_apply_val (f : compactlySupported R Mˣ V) (u : Mˣ) :
    (extendByZeroUnitsAux R M V f : LocallyConstant M V) u = (f : LocallyConstant Mˣ V) u := by
  -- `extendByZero_apply_coe` evaluates at a point of the subspace, here `⟨u, _⟩`.
  refine (compactlySupported.extendByZero_apply_coe (isOpen_range_unitsVal M) _
    ⟨(u : M), mem_range_self u⟩).trans ?_
  simp [unitsHomeomorphRange]

variable {R M V} in
private theorem extendByZeroUnitsAux_apply_of_not_isUnit (f : compactlySupported R Mˣ V) {x : M}
    (hx : ¬IsUnit x) : (extendByZeroUnitsAux R M V f : LocallyConstant M V) x = 0 :=
  compactlySupported.extendByZero_apply_of_notMem _ _ hx

variable [ContinuousMul M]

/-- **Extension by zero from the units**: the test function on `M` equal to `f` on `Mˣ` and to `0`
off `Mˣ`, as an intertwining map `C_c^∞(Mˣ, V) → C_c^∞(M, V)` of the translation
representations of `Mˣ`. -/
def extendByZeroUnits :
    (compactlySupportedRep R Mˣ Mˣ V).IntertwiningMap (compactlySupportedRep R Mˣ M V) where
  toLinearMap := extendByZeroUnitsAux R M V
  isIntertwining' g := LinearMap.ext fun f => compactlySupported.ext fun x => by
    by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      simp [compactlySupportedRep_apply_coe, Units.smul_def, ← Units.val_mul,
        extendByZeroUnitsAux_apply_val]
    · have hx' : ¬IsUnit (g⁻¹ • x) := fun h => hx <| by
        simpa [Units.smul_def] using (g.isUnit).mul h
      simp [extendByZeroUnitsAux_apply_of_not_isUnit, hx, hx']

variable {R M V}

/-- The extension by zero of `f` agrees with `f` on `Mˣ`. -/
@[simp]
theorem extendByZeroUnits_apply_val (f : compactlySupported R Mˣ V) (u : Mˣ) :
    (extendByZeroUnits R M V f : LocallyConstant M V) u = (f : LocallyConstant Mˣ V) u :=
  extendByZeroUnitsAux_apply_val f u

/-- The extension by zero vanishes off `Mˣ`. -/
@[simp]
theorem extendByZeroUnits_apply_of_not_isUnit (f : compactlySupported R Mˣ V) {x : M}
    (hx : ¬IsUnit x) : (extendByZeroUnits R M V f : LocallyConstant M V) x = 0 :=
  extendByZeroUnitsAux_apply_of_not_isUnit f hx

/-- Extension by zero from the units is injective. -/
theorem extendByZeroUnits_injective : Injective (extendByZeroUnits R M V) := fun f g h =>
  compactlySupported.ext fun u => by
    rw [← extendByZeroUnits_apply_val, h, extendByZeroUnits_apply_val]

/-- Extension by zero from `Mˣ` has the same image as extension by zero from the open subspace
`range Units.val`, since restriction along `Mˣ ≃ₜ range Units.val` is surjective. -/
private theorem range_extendByZeroUnits_eq_range_extendByZero :
    LinearMap.range (extendByZeroUnits R M V).toLinearMap =
      LinearMap.range (compactlySupported.extendByZero R V (isOpen_range_unitsVal M)) :=
  LinearMap.range_comp_of_range_eq_top _ <| LinearMap.range_eq_top.2 fun g =>
    ⟨⟨(g : LocallyConstant (range (Units.val : Mˣ → M)) V).comap (unitsHomeomorphRange M : C(_, _)),
      mem_compactlySupported.2 <| by
        exact (mem_compactlySupported.1 g.property).comp_homeomorph (unitsHomeomorphRange M)⟩,
      compactlySupported.ext fun x => by simp⟩

/-- **The image of extension by zero.** A test function on `M` is the extension by zero of a test
function on `Mˣ` exactly when it vanishes off `Mˣ`. -/
theorem mem_range_extendByZeroUnits_iff {f : compactlySupported R M V} :
    f ∈ LinearMap.range (extendByZeroUnits R M V).toLinearMap ↔
      ∀ x : M, ¬IsUnit x → (f : LocallyConstant M V) x = 0 := by
  -- The image is that of extension by zero from the open subspace of units, which is the kernel
  -- of restriction to its closed complement.
  rw [range_extendByZeroUnits_eq_range_extendByZero,
    ← (compactlySupported.exact_extendByZero_restrict (isOpen_range_unitsVal M)).linearMap_ker_eq,
    LinearMap.mem_ker]
  -- A point lies off `range Units.val` exactly when it is not a unit, by definition of `IsUnit`.
  refine ⟨fun hf x hx => ?_, fun hf => compactlySupported.ext fun x => ?_⟩
  · simpa using congr_arg
      (fun g : compactlySupported R ((range (Units.val : Mˣ → M))ᶜ : Set M) V => g.val ⟨x, hx⟩) hf
  · simpa using hf x x.property

/-- **Test functions on a group with zero vanishing at `0`.** For a group with zero `G₀`, the image
of extension by zero from `G₀ˣ` is the kernel of evaluation at `0`. -/
theorem range_extendByZeroUnits {G₀ : Type*} [GroupWithZero G₀] [TopologicalSpace G₀]
    [ContinuousMul G₀] [IsOpenUnits G₀] [T2Space G₀] :
    LinearMap.range (extendByZeroUnits R G₀ V).toLinearMap =
      LinearMap.ker (compactlySupported.evalₗ R V (0 : G₀)) := by
  ext f
  rw [mem_range_extendByZeroUnits_iff, LinearMap.mem_ker, compactlySupported.evalₗ_apply]
  exact ⟨fun h => h 0 not_isUnit_zero, fun h x hx => by
    rwa [not_ne_iff.1 (isUnit_iff_ne_zero.not.1 hx)]⟩

/-- **Distributions supported at `0`.** On a group with zero `G₀`, the functionals on `C_c^∞(G₀, R)`
vanishing on every extension by zero from `G₀ˣ` are the multiples of evaluation at `0`. -/
theorem dualAnnihilator_range_extendByZeroUnits {R : Type*} [CommRing R] {G₀ : Type*}
    [GroupWithZero G₀] [TopologicalSpace G₀] [ContinuousMul G₀] [IsOpenUnits G₀] [T2Space G₀] :
    (LinearMap.range (extendByZeroUnits R G₀ R).toLinearMap).dualAnnihilator =
      R ∙ compactlySupported.evalₗ R R (0 : G₀) := by
  rw [range_extendByZeroUnits, compactlySupported.dualAnnihilator_ker_evalₗ]

end TauCeti
