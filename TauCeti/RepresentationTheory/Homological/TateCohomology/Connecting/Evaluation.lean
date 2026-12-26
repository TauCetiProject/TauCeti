/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.HomologySequence
public import TauCeti.RepresentationTheory.Rep.Ihom

/-!
# Connecting maps in Tate cohomology and evaluation

Let `G` be a finite group, `0 → M₁ → M₂ → M₃ → 0` a short exact sequence of representations of `G`
over `k` split over `k`, and `N` a representation. This file compares, after evaluation
`M ⊗ Homₖ(M, N) ⟶ N`, the connecting map of the sequence tensored with `Homₖ(M₁, N)` with the
connecting map of the dual sequence tensored with `M₃`.

## Main statements

* `TauCeti.TateCohomology.map_ihom_ev_app_δ_add_map_ihom_ev_app_δ_eq_zero`: the two composites are
  opposite to each other.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter VI, §7.
-/

public section

universe u

open CategoryTheory MonoidalCategory Rep

namespace TauCeti.TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

/-- **The connecting maps of `M₃ ⊗ S'` and of `S ⊗ Homₖ(M₁, N)`, followed by the evaluations, are
opposite to each other.** Here `S : 0 → M₁ → M₂ → M₃ → 0` has a `k`-linear retraction of its first
map and `S' : 0 → Homₖ(M₃, N) → Homₖ(M₂, N) → Homₖ(M₁, N) → 0` is its dual. So for a class `z` of
degree `n` in `M₃ ⊗ Homₖ(M₁, N)` the two images in `Ĥⁿ⁺¹(G, N)` add to zero. -/
theorem map_ihom_ev_app_δ_add_map_ihom_ev_app_δ_eq_zero {S : ShortComplex (Rep k G)}
    (hS : S.ShortExact)
    {r : S.X₂.V →ₗ[k] S.X₁.V} (hr : Function.LeftInverse r S.f.hom) (N : Rep k G) (n : ℤ)
    (h₁ : ((S.ihomShortComplex N).map (tensorLeft S.X₃)).ShortExact)
    (h₂ : (S.map (tensorRight ((ihom S.X₁).obj N))).ShortExact)
    (z : tateCohomology (S.X₃ ⊗ (ihom S.X₁).obj N) n) :
    (tateCohomologyFunctor (n + 1)).map ((ihom.ev S.X₃).app N) (_root_.TateCohomology.δ h₁ n z) +
      (tateCohomologyFunctor (n + 1)).map ((ihom.ev S.X₁).app N)
        (_root_.TateCohomology.δ h₂ n z) = 0 := by
  have := hS.epi_g
  let U := S.ihomShortComplex N
  have : Epi (S.g ▷ U.X₂) := (shortExact_map_tensorRight_of_leftInverse hS.exact U.X₂ hr).epi_g
  have : Epi (S.X₃ ◁ U.g) := h₁.epi_g
  have := h₁.mono_f
  have := h₂.mono_f
  let P : S.X₂ ⊗ U.X₂ ⟶ S.X₃ ⊗ U.X₃ := S.g ▷ U.X₂ ≫ S.X₃ ◁ U.g
  have : Epi P := epi_comp _ _
  let R := ShortComplex.kernelSequence P
  let a : R ⟶ U.map (tensorLeft S.X₃) := ShortComplex.homMk
    (h₁.exact.lift (R.f ≫ S.g ▷ U.X₂) ((Category.assoc _ _ _).trans R.zero))
    (S.g ▷ U.X₂) (𝟙 _) (h₁.exact.lift_f _ _) (Category.comp_id _).symm
  let b : R ⟶ S.map (tensorRight U.X₃) := ShortComplex.homMk
    (h₂.exact.lift (R.f ≫ S.X₂ ◁ U.g) ((Category.assoc _ _ _).trans
      ((congrArg (R.f ≫ ·) (whisker_exchange S.g U.g)).trans R.zero)))
    (S.X₂ ◁ U.g) (𝟙 _) (h₂.exact.lift_f _ _)
    ((whisker_exchange S.g U.g).trans (Category.comp_id _).symm)
  -- `a.τ₃` and `b.τ₃` are identities by construction.
  have hz : (tateCohomologyFunctor n).map (𝟙 (S.X₃ ⊗ (ihom S.X₁).obj N)) z = z :=
    ConcreteCategory.congr_hom ((tateCohomologyFunctor n).map_id _) z
  exact map_δ_add_map_δ_eq_zero (TauCeti.kernelSequence_shortExact P) h₁ h₂ a b
    ((ihom.ev S.X₃).app N) ((ihom.ev S.X₁).app N) (((ihom.ev S.X₂).app N))
    (hS.exact.rep_comp_ihom_ev_app_add_comp_ihom_ev_app hr N R.f
      a.τ₁ b.τ₁ a.comm₁₂ b.comm₁₂) n hz hz

end TauCeti.TateCohomology
