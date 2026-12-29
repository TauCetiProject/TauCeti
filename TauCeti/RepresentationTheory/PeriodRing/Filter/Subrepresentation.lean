/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Filter.Basic

import TauCeti.LinearAlgebra.Submodule.FixedBySemilinear
import TauCeti.LinearAlgebra.TensorProduct.Retraction

/-!
# Filter-admissibility of subrepresentations

Admissibility along a filter `l` (surjectivity of `Representation.periodComparisonFilter`) passes to
subrepresentations, and more generally along finitely many jointly injective maps that are
equivariant along `l`. The coefficients may be a commutative ring `F`, such as `ℤ_[p]`. The period
ring `B` has to be a domain, flat over `F`, and an algebra over a field `K` under `F`, and to
satisfy invariant-fraction divisibility along `l`: if `c ≠ 0` and `(g • b) * c = b * (g • c)` for
`l`-almost every `g`, then `c` divides `b`.

## Main results

Both results are for `B` as above.

* `Representation.periodComparisonFilter_surjective_of_jointly_injective`: a representation with
  finitely many jointly injective linear maps to `l`-admissible representations, each equivariant at
  `l`-almost every `g`, is `l`-admissible.
* `Representation.periodComparisonFilter_surjective_of_injective`: the case of one injective map.

## References

* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), §5.2;
  J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994), 113–184.
* Adapted from `New.Period.IsAdmissible.of_jointly_injective` in
  `src/Lib/PadicHodge/Crystalline/Regularity.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter
open scoped TensorProduct

namespace Representation

variable {F : Type*} (K : Type*) {G B E V : Type*} [CommRing F] [Field K] [Algebra F K]
  [CommRing B] [IsDomain B] [Algebra F B] [Algebra K B] [IsScalarTower F K B] [Module.Flat F B]
  [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  {ρ : Representation F G V} {l : Filter G}

include K in
/-- **Admissibility along `l` passes to subrepresentations of finite products.** Let `B` be a
domain, flat over the coefficient ring `F`, and an algebra over a field `K` under `F`, and assume
invariant-fraction divisibility along `l`. If the finitely many `τ i` are admissible along `l` and
`f i : V → W i` are jointly injective linear maps such that `f i` intertwines `ρ` and `τ i` at
`l`-almost every `g`, then `ρ` is admissible along `l`. -/
theorem periodComparisonFilter_surjective_of_jointly_injective {κ : Type*} [Finite κ]
    {W : κ → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    {τ : ∀ i, Representation F G (W i)}
    (hfrac : ∀ ⦃b c : B⦄, c ≠ 0 → (∀ᶠ g in l, (g • b) * c = b * (g • c)) → c ∣ b)
    (f : ∀ i, V →ₗ[F] W i) (hf : ∀ i, ∀ᶠ g in l, ∀ v, f i (ρ g v) = τ i g (f i v))
    (hinj : Function.Injective (LinearMap.pi f))
    (h : ∀ i, Function.Surjective ((τ i).periodComparisonFilter B E l)) :
    Function.Surjective (ρ.periodComparisonFilter B E l) := by
  simp only [periodComparisonFilter_surjective_iff_span_eq_top, coe_periodInvariantsFilter] at h ⊢
  -- `B ⊗[F] W i` is free over `B`, being the scalar extension of `K ⊗[F] W i`
  have (i : κ) : Module.Free B (B ⊗[F] W i) :=
    .of_equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange F K B B (W i))
  obtain ⟨Ψ, hΨ⟩ := TauCeti.exists_leftInverse_pi_baseChange_of_flat K (A := B) f hinj
  exact TauCeti.span_fixed_eq_top_of_retraction (σ := ρ.periodAction B)
    (τ := fun i ↦ (τ i).periodAction B) hfrac h (fun i ↦ (f i).baseChange B)
    (fun i x ↦ (hf i).mono fun g hg ↦ (periodAction_baseChange_apply_of_forall hg x).symm) Ψ hΨ

include K in
/-- **Admissibility along `l` passes to subrepresentations**: the case of one injective map of
`periodComparisonFilter_surjective_of_jointly_injective`, under the same hypotheses on `B`. -/
theorem periodComparisonFilter_surjective_of_injective {W : Type*} [AddCommGroup W] [Module F W]
    {τ : Representation F G W}
    (hfrac : ∀ ⦃b c : B⦄, c ≠ 0 → (∀ᶠ g in l, (g • b) * c = b * (g • c)) → c ∣ b)
    (f : V →ₗ[F] W) (hf : ∀ᶠ g in l, ∀ v, f (ρ g v) = τ g (f v)) (hinj : Function.Injective f)
    (h : Function.Surjective (τ.periodComparisonFilter B E l)) :
    Function.Surjective (ρ.periodComparisonFilter B E l) :=
  periodComparisonFilter_surjective_of_jointly_injective K (κ := Unit) hfrac (fun _ ↦ f)
    (fun _ ↦ hf) (fun _ _ hxy ↦ hinj (by simpa using congrFun hxy ())) fun _ ↦ h

end Representation
