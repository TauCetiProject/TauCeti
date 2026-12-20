/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.FiberProduct
public import TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Prod
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Slice

/-!
# Local orientability of transverse cuts and fiber products

The fiber product of two implicit atlases (`TauCeti.ImplicitAtlas.fiberProd`) is cut out of
their product by the matching condition `f_(I₁)(x) = g_(I₂)(y)`, through joint charts whose first,
*normal*, coordinate vanishes exactly on the matching fiber products
(`TauCeti.ImplicitAtlas.Core.transverseCut`). For a fiber product over an `n`-manifold `M` this
normal coordinate is `ν_Δ ∘ (f_(I₁) × g_(I₂))`, for local normal coordinates `ν_Δ` of the
diagonal of `M`, each defined near one point of the diagonal (a single one on all of `M × M`
exists only when the normal bundle of the diagonal is trivial). This file proves that the fiber
product of locally orientable atlases is locally orientable when the joint charts at its regular
zeros have such a normal coordinate (`TauCeti.ImplicitAtlas.IsLocallyOrientable.fiberProd`), as
the construction of its virtual fundamental class requires.

The reason is that the normal coordinate is invariant under the isotropy groups, since the maps
`f_(I₁)` and `g_(I₂)` are. In general (`TauCeti.ImplicitAtlas.IsLocallyOrientable.transverseCut`):
let `𝒜` be a locally orientable atlas of virtual dimension `d + k` and cut it along
subthickenings `C_I`, with charts at the regular zeros `x` of the cut whose normal coordinate, with
values in a space `V` of dimension `k`, cuts out `C_I` and is invariant under the elements of
`Γ_I` fixing `x`. Such an element `g` then acts on the local orientation line of the cut,
`H_(d + m_I)(C_I, C_I ∖ {x}; ℤ)`, as it acts on the local orientation line
`H_(d + k + m_I)(X_I, X_I ∖ {x}; ℤ)` of the ambient thickening
(`TauCeti.localHomologyMap_uliftInt_slice_eq_smul`). By local orientability of `𝒜` this is the
sign of its determinant on `E_I`, which the cut shares with `𝒜`.

In terms of orientation lines, the stabilizer acts trivially on the line `o_M^∨` of the normal
directions, so on `o_X ⊗ o_Y ⊗ o_M^∨` it acts as on `o_X ⊗ o_Y`, the local orientation line of the
product atlas, which is locally orientable (`TauCeti.ImplicitAtlas.IsLocallyOrientable.prod`).

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.1.2 (locally
  orientable implicit atlases), Definition 6.3.1 (product implicit atlases) and the introduction to
  Section 5, which names the fiber-product property of virtual classes.
-/

public section

open CategoryTheory Set Module

namespace TauCeti.ImplicitAtlas

section TransverseCut

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {d' : ℤ} {𝒜 : ImplicitAtlas.Core Γ E ρ T act X}
  {C : ∀ I : Finset A, Set (T I)} {hC : 𝒜.IsSubthickening C} {Y : Set X}
  {hY : C ∅ = 𝒜.baseHomeomorph ⁻¹' Y} {R : ∀ I : Finset A, Set (C I)}
  {hR : (𝒜.restrictThickening hC Y hY).IsRegLocusShrinking R}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {d : ℤ}

/-- **Local orientability of a transverse cut with an invariant normal coordinate.** Let `𝒜` be
the data of a locally orientable implicit atlas `𝒜'` of virtual dimension `d + dim V`, with
thickenings in `Type`, and let its transverse cut along subthickenings `C_I`
(`TauCeti.ImplicitAtlas.Core.transverseCut`) have virtual dimension `d`. Suppose that at every
regular zero `x` of the cut there is a chart of `X_I` around `x`, with values in
`V × ℝ^(d + m_I)`, whose first, normal, coordinate cuts out `C_I` on its source and is preserved
by every element of `Γ_I` fixing `x`: this is the case `I = J` of joint charts with a normal
coordinate invariant near `x`. Then the transverse cut is locally orientable. -/
theorem IsLocallyOrientable.transverseCut {𝒜' : ImplicitAtlas Γ E ρ T act X d'}
    (h : 𝒜'.IsLocallyOrientable) (h𝒜 : 𝒜'.toCore = 𝒜)
    (hJ : 𝒜.HasJointCharts hC hY hR V d) (hd : d' = d + finrank ℝ V)
    (he : ∀ (I : Finset A) (x : C I), x ∈ R I →
      (x : T I) ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I →
        ∃ n : ℕ, (n : ℤ) = d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ) ∧
          ∃ e : OpenPartialHomeomorph (T I) (V × EuclideanSpace ℝ (Fin n)),
            (x : T I) ∈ e.source ∧ (∀ y ∈ e.source, y ∈ C I ↔ (e y).1 = 0) ∧
              ∀ g : (α : I) → Γ α, act I g x = x → ∀ y ∈ e.source, act I g y ∈ e.source →
                (e (act I g y)).1 = (e y).1) :
    (Core.transverseCut hJ).IsLocallyOrientable := by
  subst h𝒜
  refine isLocallyOrientable_iff.2 fun I x hx hx₀ g hg n hn ↦ ?_
  rw [Core.toCore_transverseCut, Core.regLocus_restrictRegLocus] at hx
  rw [Core.toCore_transverseCut, Core.mem_kuranishiZeroSet_restrictRegLocus,
    Core.mem_kuranishiZeroSet_restrictThickening] at hx₀
  have hreg : (x : T I) ∈ 𝒜'.regLocus I := by
    simpa using hR.subset_regLocus I hx
  have hgx : act I g x = x := by simpa using congrArg Subtype.val hg
  obtain ⟨m, hm, e, hxe, heC, heν⟩ := he I x hx hx₀
  obtain rfl : n = m := by omega
  -- `g` acts on the local orientation line of `X_I` at `x` by the sign of its determinant.
  have hamb := h.localHomologyMap_eq hreg hx₀ hgx (n := finrank ℝ V + n) (by push_cast; omega)
  -- The normal coordinate is invariant, so `g` acts on that of `C_I` by the same sign.
  exact localHomologyMap_uliftInt_slice_eq_smul e heC x.property hxe hgx
    (Homeomorph.preimage_singleton_subset_of_apply_eq hgx) (heν g hgx)
    (fun y ↦ coe_restrictAct_apply _ _)
    (Homeomorph.preimage_singleton_subset_of_apply_eq hg) rfl
    finrank_euclideanSpace_fin hamb

end TransverseCut

section FiberProduct

universe u v

variable {A₁ A₂ : Type*} [DecidableEq A₁] [DecidableEq A₂]
  {Γ₁ : A₁ → Type u} [∀ a, Group (Γ₁ a)] [∀ a, Finite (Γ₁ a)]
  {E₁ : A₁ → Type v} [∀ a, NormedAddCommGroup (E₁ a)] [∀ a, NormedSpace ℝ (E₁ a)]
  [∀ a, FiniteDimensional ℝ (E₁ a)] {ρ₁ : ∀ a, Representation ℝ (Γ₁ a) (E₁ a)}
  {T₁ : Finset A₁ → Type} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  {act₁ : ∀ I : Finset A₁, ((a : I) → Γ₁ a) →* (T₁ I ≃ₜ T₁ I)}
  {X₁ : Type*} [TopologicalSpace X₁] {d₁ : ℤ}
  {Γ₂ : A₂ → Type u} [∀ b, Group (Γ₂ b)] [∀ b, Finite (Γ₂ b)]
  {E₂ : A₂ → Type v} [∀ b, NormedAddCommGroup (E₂ b)] [∀ b, NormedSpace ℝ (E₂ b)]
  [∀ b, FiniteDimensional ℝ (E₂ b)] {ρ₂ : ∀ b, Representation ℝ (Γ₂ b) (E₂ b)}
  {T₂ : Finset A₂ → Type} [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₂ : ∀ I : Finset A₂, ((b : I) → Γ₂ b) →* (T₂ I ≃ₜ T₂ I)}
  {X₂ : Type*} [TopologicalSpace X₂] {d₂ : ℤ}
  {M : Type*} [TopologicalSpace M]
  {f : ∀ I : Finset A₁, T₁ I → M} {g : ∀ I : Finset A₂, T₂ I → M}
  {W : ∀ I : Finset (A₁ ⊕ A₂), Set (fiberThickening f g I)}

/-- **The fiber product of locally orientable atlases is locally orientable.** Let `𝒜₁` and `𝒜₂`
be locally orientable implicit atlases, with thickenings in `Type`, and let their fiber product
over compatible maps `f` and `g` to `M` (`TauCeti.ImplicitAtlas.fiberProd`) be cut out by joint
charts with `n` normal coordinates. Suppose that at every regular zero `(x, y)` of the fiber
product there are a map `ν_Δ : M × M → ℝⁿ` vanishing exactly on the diagonal within some
`U ⊆ M × M`, and a chart of `X₁_(I₁) × X₂_(I₂)` around `(x, y)`, with values in
`ℝⁿ × ℝ^(d₁ + d₂ - n + m_I)`, that `f_(I₁) × g_(I₂)` maps into `U` and whose first coordinate is
`ν_Δ ∘ (f_(I₁) × g_(I₂))`, as for a local normal coordinate of the diagonal of an `n`-manifold
`M` on a neighbourhood `U` of `(f_(I₁) x, g_(I₂) y)`. Then the fiber product is locally
orientable: its isotropy groups act trivially on the normal coordinate, since `f` and `g` are
invariant. -/
theorem IsLocallyOrientable.fiberProd {𝒜₁ : ImplicitAtlas Γ₁ E₁ ρ₁ T₁ act₁ X₁ d₁}
    {𝒜₂ : ImplicitAtlas Γ₂ E₂ ρ₂ T₂ act₂ X₂ d₂} (h₁ : 𝒜₁.IsLocallyOrientable)
    (h₂ : 𝒜₂.IsLocallyOrientable) (hf : 𝒜₁.toCore.IsCompatibleMap f)
    (hg : 𝒜₂.toCore.IsCompatibleMap g)
    (hW : ((𝒜₁.toCore.prod 𝒜₂.toCore).restrictThickening (isSubthickening_fiberThickening hf hg)
      (fiberBase 𝒜₁.toCore 𝒜₂.toCore f g) fiberThickening_empty).IsRegLocusShrinking W)
    (n : ℕ) (hJ : (𝒜₁.toCore.prod 𝒜₂.toCore).HasJointCharts
      (isSubthickening_fiberThickening hf hg) fiberThickening_empty hW
      (EuclideanSpace ℝ (Fin n)) (d₁ + d₂ - n))
    (he : ∀ (I : Finset (A₁ ⊕ A₂)) (x : fiberThickening f g I), x ∈ W I →
      (x : T₁ I.toLeft × T₂ I.toRight) ∈
          kuranishiZeroSet (𝒜₁.toCore.prod 𝒜₂.toCore).kuranishi ∅ I →
        ∃ m : ℕ, (m : ℤ) = d₁ + d₂ - n + ∑ α ∈ I, (finrank ℝ (Sum.elim E₁ E₂ α) : ℤ) ∧
          ∃ (U : Set (M × M)) (νΔ : M × M → EuclideanSpace ℝ (Fin n)),
            (∀ p ∈ U, νΔ p = 0 ↔ p.1 = p.2) ∧
            ∃ e : OpenPartialHomeomorph (T₁ I.toLeft × T₂ I.toRight)
                (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
              (x : T₁ I.toLeft × T₂ I.toRight) ∈ e.source ∧ ∀ y ∈ e.source,
                (f I.toLeft y.1, g I.toRight y.2) ∈ U ∧
                  (e y).1 = νΔ (f I.toLeft y.1, g I.toRight y.2)) :
    (fiberProd 𝒜₁ 𝒜₂ hf hg hW n hJ).IsLocallyOrientable := by
  have hcut := (h₁.prod h₂).transverseCut (toCore_prod 𝒜₁ 𝒜₂) hJ
    (by rw [finrank_euclideanSpace_fin]; ring) fun I x hx hx₀ ↦ by
      obtain ⟨m, hm, U, νΔ, hΔ, e, hxe, he₁⟩ := he I x hx hx₀
      refine ⟨m, hm, e, hxe, fun y hy ↦ ?_, fun γ _ y hy hγy ↦ ?_⟩
      · rw [mem_fiberThickening, (he₁ y hy).2, hΔ _ (he₁ y hy).1]
      · rw [(he₁ _ hγy).2, (he₁ y hy).2, prodAct_apply]
        exact congrArg νΔ (Prod.ext (hf.apply_act _ _ _) (hg.apply_act _ _ _))
  -- The fiber product is the transverse cut, with the same data.
  refine isLocallyOrientable_iff.2 fun I x hx hx₀ γ hγ m hm ↦ ?_
  rw [toCore_fiberProd, ← Core.toCore_transverseCut hJ] at hx hx₀
  exact hcut.localHomologyMap_eq hx hx₀ hγ hm

end FiberProduct

end TauCeti.ImplicitAtlas
