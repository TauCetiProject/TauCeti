/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.Analytic.FiniteInvariants
import TauCeti.Analysis.Calculus.SymmetricAlgebra
import TauCeti.RepresentationTheory.SymmetricAlgebra.OrbitSeparation

/-!
# The quotient of a complex vector space by a finite linear group, analytically

Let `ρ` be a representation of a finite group `G` on a finite-dimensional complex vector space `V`,
and let the finite family `f` generate the algebra `Sym(V*)^G` of invariant polynomial functions;
such families exist by `Representation.exists_finset_adjoin_eq_symmetricAlgebraInvariants`. The
polynomial map `F = (f i)ᵢ : V → ℂ^ι`, whose value at `v` is written with the evaluations
`SymmetricAlgebra.lift (Module.Dual.eval ℂ V v)`, presents the quotient `V / G` analytically:

* its fibres are the orbits of `G`, and it is proper, so the orbit space is homeomorphic to the
  closed image of `F`;
* a function which is holomorphic at `v₀` and invariant there under the stabilizer of `v₀` is near
  `v₀` of the form `Γ ∘ F` with `Γ` holomorphic at `F v₀`;
* a function which is holomorphic at `v₀` and invariant under `G` near `v₀` is of the form `Γ ∘ F`
  on the preimage under `F` of a neighbourhood of `F v₀`.

So the invariant sections of the sheaf of holomorphic functions on `V` are the functions on the
image of `F` which are locally restrictions of holomorphic functions on `ℂ^ι`. At `v₀ = 0` this
says that the invariant convergent power series are the convergent power series in the `f i`.

## Main results

* `Representation.lift_eval_invariants_eq_iff`: the fibres of `F` are the orbits.
* `Representation.isProperMap_lift_eval_invariants`: `F` is proper.
* `Representation.exists_analyticAt_eventually_eq_comp_invariants`: holomorphic functions
  invariant under the stabilizer of `v₀` are, near `v₀`, holomorphic functions of the invariants.
* `Representation.exists_analyticAt_eventually_forall_eq_comp_invariants`: for functions
  invariant under `G`, the same on the preimage of a neighbourhood of `F v₀`.

## References

* H. Cartan, *Quotient d'un espace analytique par un groupe d'automorphismes*, in *Algebraic
  Geometry and Topology*, Princeton University Press (1957), 90–102.
-/

public section

open Filter Module
open scoped Topology

namespace Representation

section Field

variable {K G V ι : Type*} [Field K] [Group G] [Finite G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V) {f : ι → SymmetricAlgebra K (Dual K V)}

/-- If `f` generates the invariant polynomial functions of a finite linear group, then two vectors
have the same image under `(f i)ᵢ` exactly when they lie in the same orbit. -/
theorem lift_eval_invariants_eq_iff
    (hf : Algebra.adjoin K (Set.range f) = ρ.dual.symmetricAlgebraInvariants) {v w : V} :
    (fun i ↦ SymmetricAlgebra.lift (Dual.eval K V v) (f i)) =
        (fun i ↦ SymmetricAlgebra.lift (Dual.eval K V w) (f i)) ↔ ∃ g : G, ρ g v = w := by
  rw [← forall_mem_symmetricAlgebraInvariants_lift_eval_eq_iff, ← hf, funext_iff]
  refine ⟨fun h ↦ ?_, fun h i ↦ h _ (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  -- The elements at which two evaluations agree form a subalgebra.
  exact Algebra.adjoin_le (S := AlgHom.equalizer _ _) (Set.range_subset_iff.2 h)

end Field

variable {G V ι : Type*} [Group G] [Finite G] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) {f : ι → SymmetricAlgebra ℂ (Dual ℂ V)}

/-- **The quotient map by a finite linear group is proper.** If the family `f` generates the
invariant polynomial functions, the map `v ↦ (f i v)ᵢ` is proper. -/
theorem isProperMap_lift_eval_invariants
    (hf : Algebra.adjoin ℂ (Set.range f) = ρ.dual.symmetricAlgebraInvariants) :
    IsProperMap fun v i ↦ SymmetricAlgebra.lift (Dual.eval ℂ V v) (f i) := by
  classical
  let := ρ.dual.symmetricAlgebraMulSemiringAction
  have := ρ.dual.smulCommClass_symmetricAlgebraMulSemiringAction
  rw [symmetricAlgebraInvariants_eq_fixedPoints] at hf
  have hcont (i : ι) : Continuous fun v ↦ SymmetricAlgebra.lift (Dual.eval ℂ V v) (f i) :=
    continuous_iff_continuousAt.2 fun v ↦ (SymmetricAlgebra.analyticAt_lift_eval _ v).continuousAt
  -- Finitely many of the invariants bound the coordinates in a basis.
  let b := finBasis ℂ V
  choose s hs using fun j ↦ TauCeti.exists_forall_norm_le_of_norm_invariants_le hf
    (SymmetricAlgebra.ι ℂ _ (b.coord j))
  let t := Finset.univ.biUnion s
  -- So already the map given by these invariants is proper.
  refine isProperMap_of_comp_of_t2 (continuous_pi hcont)
    (g := fun (y : ι → ℂ) (i : t) ↦ y i) (by fun_prop)
    (isProperMap_iff_isCompact_preimage.2 ⟨continuous_pi fun i ↦ hcont i, fun K hK ↦ ?_⟩)
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  refine Metric.isCompact_of_isClosed_isBounded
    (hK.isClosed.preimage (continuous_pi fun i : t ↦ hcont i)) ?_
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  choose C hC using fun j ↦ hs j R
  refine isBounded_iff_forall_norm_le.2 ⟨∑ j, C j * ‖b j‖, fun v hv ↦ ?_⟩
  calc ‖v‖ = ‖∑ j, b.repr v j • b j‖ := by rw [b.sum_repr]
    _ ≤ ∑ j, ‖b.repr v j • b j‖ := norm_sum_le _ _
    _ ≤ ∑ j, C j * ‖b j‖ := Finset.sum_le_sum fun j _ ↦ by
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa using hC j (SymmetricAlgebra.lift (Dual.eval ℂ V v)) fun i hi ↦
        (norm_le_pi_norm (fun i : t ↦ SymmetricAlgebra.lift (Dual.eval ℂ V v) (f i))
          ⟨i, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hi⟩⟩).trans (hR _ hv)

variable [Fintype ι]

/-- **Invariant holomorphic functions are holomorphic functions of the invariants.** Let the finite
family `f` generate the invariant polynomial functions of a finite linear group `G` on `V`, and let
`u` be holomorphic at `v₀` and invariant near `v₀` under the stabilizer of `v₀`. Then there is a
function `Γ` of the `f i`, holomorphic at the image of `v₀`, with `u v = Γ (f i v)ᵢ` near `v₀`. -/
theorem exists_analyticAt_eventually_eq_comp_invariants
    (hf : Algebra.adjoin ℂ (Set.range f) = ρ.dual.symmetricAlgebraInvariants) {u : V → ℂ} {v₀ : V}
    (hu : AnalyticAt ℂ u v₀) (hinv : ∀ g, ρ g v₀ = v₀ → ∀ᶠ v in 𝓝 v₀, u (ρ g v) = u v) :
    ∃ Γ : (ι → ℂ) → ℂ,
      AnalyticAt ℂ Γ (fun i ↦ SymmetricAlgebra.lift (Dual.eval ℂ V v₀) (f i)) ∧
      ∀ᶠ v in 𝓝 v₀, u v = Γ fun i ↦ SymmetricAlgebra.lift (Dual.eval ℂ V v) (f i) := by
  let := ρ.dual.symmetricAlgebraMulSemiringAction
  have := ρ.dual.smulCommClass_symmetricAlgebraMulSemiringAction
  rw [symmetricAlgebraInvariants_eq_fixedPoints] at hf
  let : MulAction G V := .compHom V ρ
  have hsmul (g : G) (v : V) : g • v = ρ g v := rfl
  -- Write `u` as a function of the coordinates in a basis.
  let b := finBasis ℂ V
  have hz (v : V) : (fun j ↦ SymmetricAlgebra.lift (Dual.eval ℂ V v)
      (SymmetricAlgebra.ι ℂ _ (b.coord j))) = b.equivFun v := by
    ext j
    simp
  have key := TauCeti.exists_analyticAt_eventually_eq_comp_invariants (G := G) (x₀ := v₀)
    (ev := fun v : V ↦ SymmetricAlgebra.lift (Dual.eval ℂ V v))
    (z := fun j ↦ SymmetricAlgebra.ι ℂ _ (b.coord j)) (u := u ∘ b.equivFun.symm) hf
    (fun g v p ↦ by
      rw [hsmul, symmetricAlgebraMulSemiringAction_smul, lift_eval_symmetricAlgebra_dual,
        inv_self_apply])
    (fun v w h ↦ eval_apply_injective ℂ (SymmetricAlgebra.lift.injective h))
    (fun p ↦ (SymmetricAlgebra.analyticAt_lift_eval p v₀).continuousAt)
    (by
      rw [hz]
      exact hu.comp_of_eq (b.equivFun.symm.toLinearMap.toContinuousLinearMap.analyticAt _)
        (b.equivFun.symm_apply_apply v₀))
    (fun g hg ↦ by
      simpa only [hz, hsmul, Function.comp_apply, LinearEquiv.symm_apply_apply] using hinv g hg)
  simpa only [hz, Function.comp_apply, LinearEquiv.symm_apply_apply] using key

/-- **Invariant holomorphic functions on saturated open sets.** Let the finite family `f` generate
the invariant polynomial functions of a finite linear group `G` on `V`, and let `u` be holomorphic
at `v₀` and invariant under `G` near `v₀`. Then there is a function `Γ`, holomorphic at the image of
`v₀` under `F = (f i)ᵢ`, with `u v = Γ (F v)` for *all* `v` for which `F v` is close to `F v₀`.
The values of `u` near the other points of the orbit of `v₀` are determined by the invariance. -/
theorem exists_analyticAt_eventually_forall_eq_comp_invariants
    (hf : Algebra.adjoin ℂ (Set.range f) = ρ.dual.symmetricAlgebraInvariants) {u : V → ℂ} {v₀ : V}
    (hu : AnalyticAt ℂ u v₀) (hinv : ∀ g, ∀ᶠ v in 𝓝 v₀, u (ρ g v) = u v) :
    ∃ Γ : (ι → ℂ) → ℂ,
      AnalyticAt ℂ Γ (fun i ↦ SymmetricAlgebra.lift (Dual.eval ℂ V v₀) (f i)) ∧
      ∀ᶠ y in 𝓝 fun i ↦ SymmetricAlgebra.lift (Dual.eval ℂ V v₀) (f i),
        ∀ v, (fun i ↦ SymmetricAlgebra.lift (Dual.eval ℂ V v) (f i)) = y → u v = Γ y := by
  obtain ⟨Γ, hΓ, h⟩ := ρ.exists_analyticAt_eventually_eq_comp_invariants hf hu fun g _ ↦ hinv g
  refine ⟨Γ, hΓ, ?_⟩
  -- The map `F` is closed, so it is enough to find a neighbourhood of each point of the fibre.
  have := (ρ.isProperMap_lift_eval_invariants hf).isClosedMap.eventually_nhds_fiber
    (p := fun v ↦ u v = Γ fun i ↦ SymmetricAlgebra.lift (Dual.eval ℂ V v) (f i))
    (fun i ↦ SymmetricAlgebra.lift (Dual.eval ℂ V v₀) (f i)) fun w hw ↦ ?_
  · filter_upwards [this] with y hy v hv
    rw [hy v hv, hv]
  obtain ⟨g, rfl⟩ := (ρ.lift_eval_invariants_eq_iff hf).1 (Eq.symm hw)
  have hg : Tendsto (ρ g⁻¹) (𝓝 (ρ g v₀)) (𝓝 v₀) := by
    simpa using ((ρ g⁻¹).continuous_of_finiteDimensional).tendsto (ρ g v₀)
  filter_upwards [hg.eventually h, hg.eventually (hinv g)] with v hv hgv
  rw [self_inv_apply] at hgv
  rw [hgv, hv, (ρ.lift_eval_invariants_eq_iff hf).2 ⟨g, ρ.self_inv_apply g v⟩]

end Representation
